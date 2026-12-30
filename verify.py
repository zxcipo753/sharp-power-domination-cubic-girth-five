#!/usr/bin/env python3
"""Self-contained proof checks and a constructive implementation for Theorem 1.

Run with python3 -B -W error verify.py
Graphs are dictionaries of sets. power_set accepts integer vertex labels.
No computations in this file are hypotheses of the analytic proof.
"""
from collections import Counter
from itertools import combinations, permutations
from random import Random

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def edge(g, a, b):
    assert a != b and b not in g.get(a, ())
    g.setdefault(a, set()).add(b)
    g.setdefault(b, set()).add(a)


def graph(edges):
    g = {}
    for a, b in edges:
        edge(g, a, b)
    return g


def nbr(g, group):
    return set().union(*(g[v] for v in group))


def close(g, old=(), seeds=()):
    seen = set(old) | set(seeds) | nbr(g, seeds)
    while True:
        added = set()
        for v in seen:
            rest = g[v] - seen
            if len(rest) == 1:
                added.update(rest)
        if not added:
            return seen
        seen.update(added)


def comps(g, V):
    remain = set(V)
    while remain:
        c = {min(remain)}
        remain -= c
        pending = list(c)
        while pending:
            new = (g[pending.pop()] & remain)
            pending.extend(new)
            remain -= new
            c.update(new)
        yield c


def relabel(g):
    ids = {v: i for i, v in enumerate(g)}
    return {ids[v]: {ids[u] for u in g[v]} for v in g}


def girth5(g):
    for v in g:
        for x, y in combinations(g[v], 2):
            if x in g[y] or (g[x] & g[y]) != {v}:
                return False
    return True


def cubic(g):
    return (all(len(N) == 3 for N in g.values())
            and len(list(comps(g, g))) == 1)


def optimum(g, largest):
    for k in range(largest + 1):
        for S in combinations(g, k):
            if len(close(g, (), S)) == len(g):
                return k
    raise AssertionError("no set within tested bound")


# Direct implementation. The exponential packing check is optional and is
# used only in tests. Choices of seeds do not use its answer.
def residual(g, O):
    h = {v: N - O for v, N in g.items() if v not in O}
    for v in O:
        r = g[v] - O
        if r:
            assert len(r) == 2
            a, b = r
            edge(h, a, b)
    assert all(len(N) == 3 for N in h.values())
    return h


def four_forts(g, U, order=None):
    # Every pair in a four-fort is within distance two.
    for a in (sorted(U) if order is None else order):
        local = (g[a] | nbr(g, g[a])) & U
        for xyz in combinations(sorted(x for x in local if x > a), 3):
            F = {a, *xyz}
            P = nbr(g, F) - F
            if all(len(g[v] & F) >= 2 for v in P):
                assert 4 <= len(P) <= 6 and all(len(g[v] & F) == 2 for v in P)
                yield F, P


def pieces(g, forts):
    # Recover h, d, v, a and the ten vertices of J other than h.
    for F, P in forts:
        if len(P) != 4:
            continue
        outside = {u: next(iter(g[u] - F)) for u in P}
        for w, t, y, z in permutations(sorted(P)):
            h, x, v = outside[w], outside[t], outside[y]
            if outside[z] != v or len((F | P) | {h, x, v}) != 11:
                continue
            if x not in g[h] or x not in g[v]:
                continue
            a, = F & g[w] & g[y]
            d, = F & g[t] & g[y]
            assert d not in g[a]
            yield h, d, v, a, F | P | {x, v}


def weight(forts, R):
    positive = [(F | P, 2-len(P & R)) for F, P in forts
                if F <= R and len(P & R) <= 1]

    # Even the optional exhaustive audit uses no recursive calls.
    best = 0
    pending = [(0, set(), 0)]
    while pending:
        i, used, value = pending.pop()
        if i == len(positive):
            best = max(best, value)
            continue
        X, w = positive[i]
        pending.append((i + 1, used, value))
        if used.isdisjoint(X):
            pending.append((i + 1, used | X, value + w))
    return 2 * (best // 2)


def five_cycle(g):
    for a in g:
        for b in g[a]:
            for c in g[b] - {a}:
                for d in g[c] - {b}:
                    for e in (g[d] - {c}) & g[a]:
                        return [a, b, c, d, e]
    return []


def opposite_pair(g):
    """For girth at least six, find two opposite vertices of a six-cycle."""
    for a in g:
        ends = set()
        for x in g[a]:
            for y in g[x] - {a}:
                for z in g[y] - {x}:
                    if z in ends:
                        return [a, z]
                    ends.add(z)
    return []


def linear_seeds(g, old=()):
    """Two phases on adjacency lists indexed by 0,...,n-1.

    The graph and the initial observed set must satisfy the paper's
    hypotheses. From an empty start the improved openings are automatic.
    No packing oracle is used.
    """
    n = len(g)
    V = range(n)
    seen = [False] * n
    for a in old:
        seen[a] = True
    seeds = []
    U = {v for v in V if not seen[v]}
    forts = list(four_forts(g, U, (v for v in V if not seen[v])))
    incident = [[] for _ in V]
    for F, P in forts:
        for v in F | P:
            incident[v].append((F, P))

    def propagate(S, trial=False):
        # Starting from closure, a new force can only occur at a newly
        # seen vertex or an observed neighbor of one.
        new = []
        for a in S:
            for v in g[a] | {a}:
                if not seen[v]:
                    seen[v] = True
                    new.append(v)
        i = 0
        while i < len(new):
            a = new[i]
            i += 1
            for v in g[a] | {a}:
                if seen[v]:
                    left = [u for u in g[v] if not seen[u]]
                    if len(left) == 1:
                        u, = left
                        seen[u] = True
                        new.append(u)
                        if trial and len(new) == 7:
                            return new
        return new

    def local_seed(T):
        # Suppress new observations outside T. Every force still checks
        # all neighbors, including those outside the test region.
        sources = T | nbr(g, T)
        for a in sorted(T):
            marked = (g[a] & T) | {a}
            size = 0
            while size < len(marked):
                size = len(marked)
                for v in sources:
                    if seen[v] or v in marked:
                        left = [u for u in g[v] if not seen[u] and u not in marked]
                        if len(left) == 1 and left[0] in T:
                            marked.add(left[0])
            if marked == T:
                return a
        raise AssertionError("no local seed")

    def live(F):
        return all(not seen[v] for v in F)

    def missing(P):
        return {v for v in P if not seen[v]}

    def no_piece_opening():
        for F, P in forts:
            if len(P) == 4:
                u, = g[min(P)] - F
                seeds.append(u)
                propagate([u])
                return [local_seed(F | missing(P))]
            if len(P) == 5:
                direct = {a for a in F if g[a] & F}
                cd, = (p for p in P if g[p] & F == F - direct)
                return [min(direct), cd]
        v = five_cycle(g)
        if not v:
            return opposite_pair(g) or [0]
        u = [next(iter(g[a] - set(v))) for a in v]
        if nbr(g, u) & set(u):
            return [v[0], v[2]]
        pair = [u[0], v[2]]
        if n == 16 and len(close(g, seeds=pair)) < n:
            return [u[1], v[3]]
        return pair

    # The ten unobserved vertices of a copy can only disappear.
    # Check h at use time. A fort can become eligible as ports appear.
    copies = list(pieces(g, forts))
    reductions = forts.copy()
    stronger = False
    if not any(seen) and n >= 12:
        used, selected = set(), []
        for h, d, _, _, core in copies:
            if h not in used and used.isdisjoint(core):
                used.update(core)
                used.add(h)
                selected.extend([h, d])
                if len(selected) == 8:
                    break
        if len(selected) < 8:
            stronger = n >= 6*len(selected)
            opening = selected or no_piece_opening()
            seeds.extend(opening)
            propagate(opening)
            reductions.clear()
            copies.clear()
    while reductions or copies:
        if reductions:
            F, P = reductions.pop()
            if not live(F):
                continue
            R = missing(P)
            if len(R) > 1:
                continue
            S = list(R) if R else [min(F)]
        else:
            h, d, v, a, core = copies.pop()
            if not live(core):
                continue
            S = [v, a] if seen[h] else [h, d]
        seeds.extend(S)
        for v in propagate(S):
            reductions.extend(incident[v])

    # Run the remaining regions together. Entries are checked lazily.
    small = forts.copy()
    border, two, remaining = list(V), list(V), list(V)
    priority = list(V) if stronger else []

    def two_touched(v):
        return (not seen[v] and live(g[v]) and
                sum(not live(g[x]) for x in g[v]) >= 2)

    def at_border(v):
        return (not seen[v] and live(g[v]) and
                any(seen[u] for x in g[v] for u in g[x]))

    def two_black(v):
        return not seen[v] and sum(seen[u] for u in g[v]) == 1

    def first(stack, test):
        while stack and not test(stack[-1]):
            stack.pop()
        return stack[-1] if stack else None

    def choose(fallback):
        while small:
            F, P = small.pop()
            if not live(F):
                continue
            R = missing(P)
            if len(R) <= 3 or (len(P) == 6 and len(R) == 4):
                return local_seed(F | R)
        a = first(priority, two_touched)
        if a is None:
            a = first(border, at_border)
        if a is None:
            a = first(two, two_black)
            return fallback if a is None else a
        trial = propagate([a], trial=True)
        assert 6 <= len(trial) <= 7
        target = None
        if len(trial) == 6:
            for v in trial:
                for F, P in incident[v]:
                    if live(F) and not missing(P):
                        target = F | set(trial)
        for v in trial:
            seen[v] = False
        return a if target is None else local_seed(target)

    while True:
        v = first(remaining, lambda u: not seen[u])
        if v is None:
            if stronger:
                assert 6*len(seeds) <= n
            return set(seeds)
        a = choose(v)
        seeds.append(a)
        for u in propagate([a]):
            small.extend(incident[u])
            two.extend(g[u])
            affected = nbr(g, g[u])
            border.extend(affected)
            if stronger:
                priority.extend(affected)


def check_linear(g, old, roots):
    # Compare the queue algorithm to the full synchronous closure, also
    # checking the separate budgets of all original components.
    labels = list(g)
    ids = {v: i for i, v in enumerate(labels)}
    fast = linear_seeds(relabel(g), [ids[v] for v in old])
    S = {labels[i] for i in fast}
    assert not S.intersection(old) and close(g, old, S) == set(g)
    assert all(6 * len(S & D) <= len(D) + 2 for D in roots)
    return S


def power_set(g, old=(), audit=False, stats=None):
    """Construct seeds in the unobserved region as in Sections 2 to 6."""
    O = set(old)
    assert close(g, O) == O and all(g[v] & O for v in O)
    seeds = set()
    stats = Counter() if stats is None else stats
    forts = list(four_forts(g, set(g) - O))
    copies = list(pieces(g, forts))

    def apply(S, D, name):
        assert set(S) <= D and not O & set(S)
        new = close(g, O, S) - O
        assert new <= D and new and len(new) % 2 == 0
        O.update(new)
        seeds.update(S)
        stats[name] += 1
        return new

    def peel(D, S, T):
        new = apply(S, D, 'peel-' + str(len(T)))
        child = list(comps(residual(g, O), D - O))
        assert T <= new and len(new - T) >= max(1, 2 * len(child) - 1)
        return child

    def solve_fort(F, P):
        X = F | P
        for s in sorted(X - O):
            if X <= close(g, O, (s,)):
                return s
        raise AssertionError("fort move unavailable")

    def region(D):
        relevant = [(F, P) for F, P in forts if F <= D]
        for F, P in relevant:
            if len(P - O) == 0:
                assert D == F
                apply([min(F)], D, 'K4')
                return []
            if len(P - O) == 1:
                return peel(D, list(P - O), F | (P - O))
        for h, d, v, a, core in copies:
            if core <= D:
                if h in O:
                    assert core == D
                    apply([v, a], D, 'ten')
                    return []
                assert h in D
                return peel(D, [h, d], core | {h})
        R = set(D)
        W = 0
        if audit:
            assert weight(relevant, R) == W
        while R:
            available = [(F, P) for F, P in relevant if F <= R]
            small = [(F, P) for F, P in available
                     if len(P - O) <= 3 or (len(P) == 6 and len(P - O) == 4)]
            opening = False
            if small:
                F, P = small[0]
                d = len(P - O)
                new = apply([solve_fort(F, P)], R, 'fort-' + str(d))
                assert F | P <= O and nbr(g, F | P) <= O
            elif not O:
                opening = True
                new = apply([min(R)], R, 'open')
                assert len(new) == 4
            else:
                touched = {u for u in R if g[u] & O}
                if touched != R:
                    s = min(nbr(g, touched) & (R - touched))
                    name = 'distance-two'
                else:
                    s = max(sorted(R), key=lambda u: len(g[u] & R))
                    name = 'touched'
                trial = close(g, O, [s])
                assert len(trial - O) >= 6
                if len(trial - O) == 6:
                    for F, P in available:
                        if not trial & F and P <= trial:
                            assert len(P - O) == 4 and len(P) in (4, 5)
                            target = F | (trial - O)
                            s = next(u for u in sorted((F | P) - O)
                                     if target <= close(g, O, [u]))
                            name = 'replace'
                            break
                new = apply([s], R, name)
                assert len(new) >= 6
            R -= new
            if audit:
                post = weight(relevant, R)
                assert post - W <= len(new) - 6 + 2 * opening
                W = post

        return []

    # Enter a component with a None marker. On exit, check the entire
    # subtree against its initial budget before processing any sibling.
    roots = list(comps(residual(g, O), set(g) - O))
    stack = [(D, None) for D in reversed(roots)]
    while stack:
        D, before = stack.pop()
        if before is None:
            assert O.isdisjoint(D)
            stack.append((D, len(seeds)))
            children = region(D)
            stack.extend((C, None) for C in reversed(children))
        else:
            assert D <= O and 6 * (len(seeds) - before) <= len(D) + 2
    assert set(g) == close(g, old, seeds)
    if audit:
        check_linear(g, old, roots)
    return seeds


# Local proof checks. Private observed neighbors represent the exterior of
# old ports. No artificial exterior help is used at the missing ports.
def gadget(m):
    M = set(('ab', 'cd')[:m])
    P = {''.join(e) for e in combinations('abcd', 2)} - M
    E = list(M) + [(e, x) for e in sorted(P) for x in e]
    return graph(E), P


def anchor(g, O, v):
    edge(g, v, v + '*')
    O.update([v, v + '*'])


def configuration(m, typ, w, t, y, z):
    g, P = gadget(m)
    O = set()
    for e in P - {w, t, y, z}:
        anchor(g, O, e)
    for a, b in [('h', w), ('h', 'x'), ('x', 'v'), ('v', y), ('v', z)]:
        edge(g, a, b)
    anchor(g, O, 'h')
    if typ == 1:
        edge(g, 'x', t)
    else:
        edge(g, 'x', 'i')
        edge(g, 'i', t)
        anchor(g, O, 'i')
    return g, O


def check_local():
    rows = Counter()
    for m in range(3):
        _, P = gadget(m)
        for d in range(4 + (m == 0)):
            for missing in combinations(sorted(P), d):
                g, _ = gadget(m)
                O = set()
                for e in P:
                    if e in missing:
                        edge(g, e, e+'*')
                    else:
                        anchor(g, O, e)
                assert close(g, O) == O and girth5(g)
                options = [u for u in set('abcd') | set(missing)
                           if len(close(g, O, [u])) == len(g)]
                assert options
                if d == 1:
                    assert missing[0] in options
                rows['fort'] += 1
        for w, t, y, z in permutations(sorted(P), 4):
            if set(y) & set(z):
                continue
            for typ in (1, 2):
                g, O = configuration(m, typ, w, t, y, z)
                assert girth5(g) and close(g, O) == O
                assert close(g, O, ['v']) - O == {w, t, y, z, 'x', 'v'}
                best = max(len(close(g, O, [s]) - O) for s in 'abcd')
                if m == 2 and typ == 1:
                    assert best == 6
                    rows['exception'] += 1
                else:
                    assert best == 10
                    rows['replaceable'] += 1
                if m == 1:
                    assert len(close(g, O, [t]) - O) == 10
                if m >= 1 and y == 'ad' and z == 'bc' and (w, t) in (
                        ('ac', 'cd'), ('cd', 'ac'), ('ac', 'bd')):
                    if m == 1 or typ == 2:
                        assert len(close(g, O, ['a']) - O) == 10
                gg = relabel(g)
                old = {i for i, v in enumerate(g) if v in O}
                assert len(power_set(gg, old, audit=True)) <= 2
    return rows


def piece():
    g, O = configuration(2, 1, 'ac', 'bd', 'ad', 'bc')
    return g, O


def check_extra_port_edges():
    # The six ports of a fully subdivided K4 can be paired by joining
    # opposite ports. The resulting cubic graph is the Petersen graph.
    g, P = gadget(0)
    for p, q in [('ab', 'cd'), ('ac', 'bd'), ('ad', 'bc')]:
        edge(g, p, q)
    F = set('abcd')
    assert cubic(g) and girth5(g) and nbr(g, F) == P
    assert all(len(g[p] & P) == 1 for p in P)
    assert (F, P) in list(four_forts(g, set(g)))
    assert len(power_set(relabel(g), audit=True)) == optimum(g, 2) == 2


def check_piece():
    g, O = piece()
    tab = dict(h='wx', w='wxac', x='wxtv', a='abcwxy', c='acdwxz',
               b='abtz', d='cdty', t='bdtvwx', v='vxwtyz', y='advy', z='bcvz')
    names = dict(w='ac', t='bd', y='ad', z='bc')
    assert len(tab) == 11 and set(g) == {names.get(s, s) for s in tab} | {'h*'}
    for s, result in tab.items():
        assert close(g, O, [names.get(s, s)]) - O == {
            names.get(u, u) for u in result}
    assert close(g, (), ['h', 'd']) == set(g)
    assert close(g, O, ['v', 'a']) == set(g)
    assert girth5(g)


def plus_piece(order=None):
    """The thirteen-vertex piece with a private neighbor at h."""
    g, P = gadget(2)
    cycle = ['h'] + ['u' + p for p in (sorted(P) if order is None else order)]
    for i, v in enumerate(cycle):
        edge(g, v, cycle[i-1])
        if i:
            edge(g, v, v[1:])
    edge(g, 'h', 'h*')
    return g, {'h', 'h*'}


def add_leaf(g, i, plus=False):
    part, _ = plus_piece() if plus else piece()
    for a in part:
        for b in part[a]:
            if a < b and 'h*' not in (a, b):
                edge(g, (i, a), (i, b))


def tree_of_pieces(leaves, plus=0):
    # Caterpillar with leaves numbered 0,...,leaves-1.
    g = {}
    for i in range(leaves):
        add_leaf(g, i, i < plus)
    if leaves == 2:
        edge(g, (0, 'h'), (1, 'h'))
    else:
        for j in range(leaves-3):
            edge(g, j, j+1)
        places = [0] + list(range(leaves-2)) + [leaves-3]
        for i, j in enumerate(places):
            edge(g, (i, 'h'), j)
    return relabel(g)


def extremal(n):
    """An extremal example for every even n >= 40 and some smaller n."""
    if n == 40:
        return tree_of_pieces(3, plus=3)
    q, rem = divmod(n+2, 6)
    r = rem // 2
    leaves = q // 2
    if rem % 2 or leaves < (4-r if q % 2 else 2):
        raise ValueError("order outside the construction")
    if not q % 2:
        return tree_of_pieces(leaves, plus=r)
    g, available = gadget(2)
    for i, (u, v) in enumerate([('ac', 'bd'), ('ad', 'bc')][:r]):
        joint = 'joint' + str(i)
        edge(g, joint, u)
        edge(g, joint, v)
        available.difference_update([u, v])
        available.add(joint)
    assert len(available) == 4-r
    for i in range(leaves):
        if len(available) < leaves-i:
            # Replace a pending attachment by two pending attachments.
            joint = 'fork' + str(i)
            endpoint = min(available)
            edge(g, endpoint, joint)
            available.remove(endpoint)
            available.add(joint)
            parent = joint
        else:
            parent = min(available)
            available.remove(parent)
        add_leaf(g, i)
        edge(g, parent, (i, 'h'))
    assert not available
    assert nbr(g, set('abcd')) | set('abcd') == set('abcd') | {'ac', 'ad', 'bc', 'bd'}
    return relabel(g)


def check_orders():
    for order in permutations(('ac', 'bd', 'ad', 'bc')):
        g, old = plus_piece(order)
        assert len(g) == 14 and girth5(g)
        for v in set(g) - {'h*'}:
            assert close(g, old, [v]) != set(g)
    for n in (22, 24, 26, 32, 34, 36, 38, *range(40, 120, 2)):
        g = extremal(n)
        assert len(g) == n and cubic(g) and girth5(g)
        q = 6 if n == 40 else (n+2)//6
        assert q <= len(power_set(g)) <= (n+2)//6
        assert len(check_linear(g, (), [set(g)])) == q
        if n in (24, 26):
            assert optimum(g, q) == q


def generate(n, forbid_short):
    """Connected cubic representatives, allowing relabelled repetitions.

    Process discovered vertices in increasing order. For the next vertex,
    choose all its remaining previously discovered neighbors, then assign
    consecutive fresh numbers to the neighbors discovered at this step.
    Every connected cubic graph admits such a numbering from any root.
    """
    g = {i: set() for i in range(n)}

    def visit(i, stop):
        if i == n:
            yield {x: set(g[x]) for x in g}
            return
        if i >= stop:
            return
        need = 3 - len(g[i])
        candidates = [j for j in range(i+1, stop) if len(g[j]) < 3 and j not in g[i]]
        for count in range(max(0, need-(n-stop)), min(need, len(candidates))+1):
            nxt = stop + need - count
            for known in combinations(candidates, count):
                added = []
                for j in known + tuple(range(stop, nxt)):
                    if forbid_short and (g[i] & g[j] or any(g[k] & g[j] for k in g[i])):
                        break
                    edge(g, i, j)
                    added.append(j)
                else:
                    yield from visit(i+1, nxt)
                for j in added:
                    g[i].remove(j)
                    g[j].remove(i)

    yield from visit(0, 1)


def exact_small(stats):
    results = {}
    for n in (4, 6, 8, 10, 12, 14, 16):
        counts = Counter()
        for g in generate(n, True):
            assert cubic(g) and girth5(g)
            upper = (n+2)//6
            gamma = optimum(g, upper)
            assert gamma <= len(power_set(g, audit=True, stats=stats)) <= upper
            counts[gamma] += 1
        results[n] = dict(sorted(counts.items()))
    assert not any(results[n] for n in (4, 6, 8))
    assert [results[n] for n in (10, 12, 14, 16)] == [
        {2: 4}, {2: 76}, {2: 1828}, {2: 43348}]
    return results


def same_graph(g, h):
    """Exact isomorphism test. g is numbered in discovery order."""
    n = len(g)
    back = [sorted(x for x in g[v] if x < v) for v in range(n)]
    image = []

    def visit(i):
        if i == n:
            return True
        choices = h[image[back[i][0]]] if i else range(n)
        for j in choices:
            if j not in image and all(image[x] in h[j] for x in back[i]):
                image.append(j)
                if visit(i + 1):
                    return True
                image.pop()
        return False

    # A bijection preserving edges preserves nonedges by cubicity.
    return visit(0)


def representatives(n):
    seen = []
    for g in generate(n, False):
        if not any(same_graph(g, h) for h in seen):
            assert cubic(g)
            seen.append(g)
            yield g


def residual_checks(stats):
    """Independently check all connected simple cubic H of order at most ten,
    testing each choice of blue edges that has no short physical cycle.
    Edge colours count as assignments on a fixed representative."""
    report = {}
    for n in (4, 6, 8, 10):
        counts = Counter()
        for g in representatives(n):
            counts['graphs'] += 1
            E = [(x, y) for x in g for y in sorted(g[x]) if x < y]
            # Any cycle of length <5 after one subdivision per blue
            # edge comes from a triangle with <2 blue edges or an
            # all-black square. Enumerate the offending edge sets.
            tri, sq = [], []
            for length, out in [(3, tri), (4, sq)]:
                for ii in combinations(range(len(E)), length):
                    deg = Counter(v for i in ii for v in E[i])
                    if len(deg) == length and min(deg.values()) == 2:
                        out.append(sum(1 << i for i in ii))
            allv = (1 << n) - 1
            adj = [sum(1 << x for x in g[u]) for u in range(n)]
            stars = [adj[u] | (1 << u) for u in range(n)]
            blue = [0] * n

            def wins(mask):
                # At an observed vertex all blue neighbors follow. The
                # remaining black neighbor follows if there is only one.
                previous = -1
                while previous != mask:
                    previous = pending = mask
                    while pending:
                        bit = pending & -pending
                        i = bit.bit_length()-1
                        pending ^= bit
                        mask |= blue[i]
                        left = adj[i] & ~mask
                        if not left & (left-1):
                            mask |= left
                    if mask == allv:
                        return True
                return False

            def colour(i, bits):
                if i < len(E):
                    x, y = E[i]
                    colour(i+1, bits)
                    blue[x] |= 1 << y
                    blue[y] |= 1 << x
                    colour(i+1, bits | (1 << i))
                    blue[x] ^= 1 << y
                    blue[y] ^= 1 << x
                    return
                for s in tri:
                    t = bits & s
                    if not t & (t-1):
                        return
                for s in sq:
                    if not bits & s:
                        return
                if any(wins(star) for star in stars):
                    counts['one'] += 1
                else:
                    assert n == 10 and any(wins(a | b) for a, b in combinations(stars, 2))
                    counts['two'] += 1
                    counts['two, blue='+str(bin(bits).count('1'))] += 1
                # Also exercise the constructive proof on a deterministic
                # subsample, expanding each blue edge into a boundary vertex
                # with a private observed neighbor.
                if bits % 503 == 0:
                    gg, old = {}, set()
                    for j, (x, y) in enumerate(E):
                        if bits & (1 << j):
                            b = n + 2*j
                            for z in (x, y, b+1):
                                edge(gg, b, z)
                            old.update((b, b+1))
                        else:
                            edge(gg, x, y)
                    assert girth5(gg)
                    power_set(gg, old, audit=True, stats=stats)
                    counts['replayed'] += 1

            colour(0, 0)
        report[n] = dict(counts)
    return report


def random_large(stats):
    rng = Random(365)
    tested = 0
    # Two cycles joined by a permutation. A new quadrangle would
    # require consecutive positions to have consecutive images.
    for k in (9, 11, 13, 18, 23, 32, 53):
        for _ in range(10):
            perm = list(range(k))
            for attempt in range(500):
                rng.shuffle(perm)
                if all((perm[i]-perm[i-1]) % k not in (1, k-1) for i in range(k)):
                    break
            else:
                raise AssertionError("no permutation found")
            g = {}
            for i in range(k):
                edge(g, i, (i+1) % k)
                edge(g, i+k, (i+1) % k + k)
                edge(g, i, k+perm[i])
            assert cubic(g) and girth5(g)
            power_set(g, audit=True, stats=stats)
            old = close(g, (), rng.sample(list(g), 1+k//12))
            power_set(g, old, audit=True, stats=stats)
            tested += 1
    return tested


def check_high_girth():
    """Test both higher-girth openings of the structural corollary."""
    def check(g, has_six):
        assert cubic(g) and girth5(g)
        assert bool(opposite_pair(g)) == has_six
        seeds = linear_seeds(g)
        assert 6*len(seeds) <= len(g) and close(g, seeds=seeds) == set(g)

    # Bipartite graphs with six-cycles.
    for k in (7, 8, 11, 14, 17, 20):
        g = graph((i, k+(i+j) % k) for i in range(k) for j in (0, 1, 3))
        check(g, True)
    # In these generalized Petersen graphs each radius-three ball
    # has the full 1+3+6+12 vertices.
    for k in (16, 20, 26, 32, 38, 44):
        g = {}
        for i in range(k):
            edge(g, i, (i+1) % k)
            edge(g, i, i+k)
            edge(g, i+k, k+(i+6) % k)
        for v in g:
            ball = {v}
            for _ in range(3):
                ball |= nbr(g, ball)
            assert len(ball) == 22
        check(g, False)


def check_separate():
    """Two residual K4s, each with its own fort and its own budget."""
    part, P = gadget(2)
    g = {(i, a): {(i, b) for b in N}
         for i in (0, 1) for a, N in part.items()}
    for p in P:
        edge(g, (0, p), (1, p))
    old = {v for v, (_, a) in enumerate(g) if a in P}
    g = relabel(g)
    assert cubic(g) and girth5(g) and close(g, old) == old
    assert len(power_set(g, old, audit=True)) == 2


def check_branching():
    """The exit count is tight when three exterior gains leave two children."""
    # Start with three copies of J on a star. Subdivide two spokes and
    # connect them to subdivisions of disjoint outer edges of a Petersen graph.
    J, _ = piece()
    g = {}
    for i in range(3):
        for a in J:
            for b in J[a]:
                if a < b and 'h*' not in (a, b):
                    edge(g, (i, a), (i, b))
    edge(g, (0, 'h'), 'center')
    for i in (1, 2):
        edge(g, (i, 'h'), ('u', i))
        edge(g, ('u', i), 'center')
    for i in range(5):
        edge(g, i, i+5)
        edge(g, i+5, (i+2) % 5 + 5)
        if i in (0, 2):
            j = i//2 + 1
            edge(g, i, ('p', j))
            edge(g, ('p', j), i+1)
            edge(g, ('p', j), ('u', j))
        else:
            edge(g, i, (i+1) % 5)
    ids = {u: i for i, u in enumerate(g)}
    old = {ids[u] for u in list(range(10)) + [('u', 1), ('u', 2), ('p', 1), ('p', 2)]}
    g = relabel(g)
    assert len(g) == 48 and cubic(g) and girth5(g)
    assert close(g, old) == old
    post = close(g, old, [ids[0, 'h'], ids[0, 'd']])
    children = list(comps(residual(g, post), set(g) - post))
    assert len(post - old) == 11 + 3 and [len(C) for C in children] == [10, 10]
    moves = Counter()
    assert len(power_set(g, old, audit=True, stats=moves)) == 6
    assert moves == Counter({'peel-11': 1, 'ten': 2})


def targeted(stats):
    # Two five-vertex residual pieces linked via the only missing ports.
    g, old = {}, set()
    for i in (0, 1):
        part, P = gadget(2)
        temp = set()
        for e in P - {'ac'}:
            anchor(part, temp, e)
        old.update((i, v) for v in temp)
        g.update({(i, v): {(i, u) for u in N} for v, N in part.items()})
    edge(g, (0, 'ac'), (1, 'ac'))
    order = sorted(g)
    gg = relabel({v: g[v] for v in order})
    obs = {i for i, v in enumerate(order) if v in old}
    assert girth5(gg)
    assert len(power_set(gg, obs, audit=True, stats=stats)) == 2
    # Put the vulnerable distance-two seed first for the replacement tests.
    for m, typ in ((1, 1), (1, 2), (2, 2)):
        g, old = configuration(m, typ, 'ac', 'bd', 'ad', 'bc')
        order = ['v'] + sorted(set(g) - {'v'})
        gg = relabel({v: g[v] for v in order})
        obs = {i for i, v in enumerate(order) if v in old}
        assert len(power_set(gg, obs, audit=True, stats=stats)) == 1
    assert stats['replace'] >= 3
    # Cross the xt edges of two copies. The first distance-two seed
    # reaches three ports of the first fort, leaving exactly one missing.
    g, O = piece()
    gg = {(i, x): {(i, y) for y in N} for i in (0, 1) for x, N in g.items()}
    for i in (0, 1):
        gg[i, 'x'].remove((i, 'bd'))
        gg[i, 'bd'].remove((i, 'x'))
        edge(gg, (i, 'x'), (1-i, 'bd'))
    for i in (0, 1):
        del gg[i, 'h*']
        gg[i, 'h'].remove((i, 'h*'))
    edge(gg, (0, 'h'), (1, 'h'))
    order = [(0, 'v')] + [x for x in gg if x != (0, 'v')]
    obs = {j for j, x in enumerate(order) if x[1] in O}
    test = relabel({v: gg[v] for v in order})
    assert cubic(test) and girth5(test)
    power_set(test, obs, audit=True, stats=stats)
    assert stats['fort-1']


def check_barriers():
    """Independently certify failure via forts, without running forces.

    With h and the exterior free, each possible seed must miss the
    neighborhood of some fort among the still hidden vertices.
    """
    for g, old in (piece(), plus_piece()):
        hidden = sorted(set(g) - old)
        possible = set(g) - {'h*'}
        for size in range(1, len(hidden) + 1):
            for labels in combinations(hidden, size):
                F = set(labels)
                P = nbr(g, F) - F
                if all(len(g[p] & F) >= 2 for p in P):
                    possible.intersection_update(F | P)
            if not possible:
                break
        assert not possible


def bridgeless_ring(t):
    """The bridgeless graph of order 14t in Section 8.2."""
    if t < 2:
        raise ValueError("at least two copies are needed")
    g = {}
    for j in range(t):
        a = 14*j
        for i in range(14):
            edge(g, a+i, a+(i+1) % 14)
        for x, y in [(1, 5), (2, 10), (3, 8), (4, 12), (6, 11), (9, 13)]:
            edge(g, a+x, a+y)
        edge(g, a+7, (a+14) % (14*t))
    return g


def bridgeless_example(n):
    """The bridgeless construction for every even order at least 36."""
    if n < 36 or n % 2:
        raise ValueError("expected an even order at least 36")
    t, extra = divmod(n, 14)
    g = bridgeless_ring(t)
    ends = [(14*i+7, 14*((i+1) % t)) for i in range(t)]
    fresh = 14*t

    def cut(a, b):
        g[a].remove(b)
        g[b].remove(a)

    if extra >= 8:
        part, ports = gadget(2)
        ids = {a: fresh+i for i, a in enumerate(sorted(part))}
        g.update({ids[a]: {ids[b] for b in part[a]} for a in part})
        fresh += 8
        freed = []
        for a, b in ends[:2]:
            cut(a, b)
            freed.extend([a, b])
        ends = list(zip(freed, sorted(ids[p] for p in ports)))
        for a, b in ends:
            edge(g, a, b)
        times = [1]*(extra-8)
        pairs = [(i, i+1) for i in range(0, extra-8, 2)]
    else:
        times, pairs = {
            0: ([], []),
            2: ([1, 1], [(0, 1)]),
            4: ([2, 1, 1], [(0, 2), (1, 3)]),
            6: ([2, 2, 2], [(1, 2), (3, 4), (5, 0)]),
        }[extra]
    v = fresh
    for (a, b), count in zip(ends, times):
        cut(a, b)
        for _ in range(count):
            edge(g, a, v)
            a, v = v, v+1
        edge(g, a, b)
    for x, y in pairs:
        edge(g, fresh+x, fresh+y)
    assert v == n
    return g


def check_ring():
    rows = [
        ({0, 1, 5, 6, 7}, {3, 9, 10, 12}),
        ({2}, {4, 6, 8, 9, 11, 12}),
        ({3}, {1, 5, 10, 11, 12, 13}),
        ({4}, {1, 2, 6, 8, 9, 10, 11, 13}),
    ]
    for n in (28, *range(36, 84, 2), 98):
        t, extra = divmod(n, 14)
        g = bridgeless_ring(t) if n == 28 else bridgeless_example(n)
        assert cubic(g) and girth5(g)
        for a in g:
            for b in list(g[a]):
                if a < b:
                    g[a].remove(b)
                    g[b].remove(a)
                    assert len(list(comps(g, g))) == 1
                    edge(g, a, b)
        seeds = {a+i for a in range(0, 14*t, 14) for i in (4, 9)}
        if extra >= 8:
            # The four labels of B in the sorted order of gadget(2).
            part, _ = gadget(2)
            F = {14*t+i for i, a in enumerate(sorted(part)) if len(a) == 1}
            P = nbr(g, F) - F
            assert F | P == set(range(14*t, 14*t+8))
            assert all(len(g[p] & F) == 2 for p in P)
            seeds.add(min(F))
        assert len(seeds) == n//7
        assert close(g, seeds=seeds) == set(g)
        observed = seeds | nbr(g, seeds)
        for a in range(0, 14*t, 14):
            block = set(range(a, a+14))
            rejected = set()
            for choices, labels in rows:
                for sign in (-1, 1):
                    F = {a+(sign*i) % 14 for i in labels}
                    P = nbr(g, F) - F
                    assert all(len(g[p] & F) == 2 for p in P)
                    S = {a+(sign*i) % 14 for i in choices}
                    assert F | P <= block and S.isdisjoint(F | P)
                    rejected.update(S)
            assert rejected == block
            for x, y in [(13, 0), (12, 11), (8, 7), (3, 2), (2, 1), (5, 6)]:
                assert a+x in observed and g[a+x] - observed == {a+y}
                observed.add(a+y)
        assert close(g, observed) == set(g)
        fast = linear_seeds(g)
        assert n//7 <= len(fast) <= n//6 and close(g, seeds=fast) == set(g)
        if n == 28:
            assert optimum(g, 4) == 4


def main():
    check_ring()
    print('Bridgeless rings, forces and fort certificates passed.', flush=True)
    local = check_local()
    assert local == Counter(fort=98, replaceable=200, exception=8)
    print('Local labelled configurations:', dict(local), flush=True)
    check_piece()
    check_orders()
    check_high_girth()
    print('Girth-six and higher-girth openings passed.', flush=True)
    print('Leaf extension and fixed-order constructions passed.', flush=True)
    check_extra_port_edges()
    check_branching()
    stats = Counter()
    targeted(stats)
    check_separate()
    check_barriers()
    print('Separate components and independent fort obstructions passed.', flush=True)
    for leaves in range(2, 15):
        g = tree_of_pieces(leaves)
        assert cubic(g) and girth5(g) and len(g) == 12*leaves-2
        assert len(power_set(g, audit=True, stats=stats)) == 2*leaves
        if leaves == 2:
            assert optimum(g, 4) == 4
    print('J table, exits and equality constructions with 2 to 14 leaves passed.', flush=True)
    # A long chain of nested single-exit reductions formerly exhausted
    # the default Python call stack. Check the ordinary construction.
    g = tree_of_pieces(360)
    assert len(g) == 4318 and cubic(g) and girth5(g)
    seeds = power_set(g, audit=False)
    assert len(seeds) == 720 and close(g, seeds=seeds) == set(g)
    assert len(check_linear(g, (), [set(g)])) == 720
    print('360 leaves: 4318 vertices, 720 seeds, full closure (audit=False).', flush=True)
    print('Residual component counts:', residual_checks(stats), flush=True)
    print('Larger test graphs (two starts each):', random_large(stats), flush=True)
    print('Small cubic girth >= 5, order -> {optimum: BFS count}:',
          exact_small(stats), flush=True)
    print('Constructive moves:', dict(sorted(stats.items())), flush=True)


if __name__ == '__main__':
    main()
