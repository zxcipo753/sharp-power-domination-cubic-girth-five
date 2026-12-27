#!/usr/bin/env python3
"""Self-contained proof checks and a constructive implementation for Theorem 1.

Run with OMP_NUM_THREADS=1 python3 -IB -W error verify.py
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


def four_forts(g, U):
    # Every pair in a four-fort is within distance two.
    for a in sorted(U):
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
                            s = next(u for u in sorted(F)
                                     if len(close(g, O, [u]) - O) >= 10)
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


def tree_of_pieces(leaves):
    # Caterpillar with leaves numbered 0,...,leaves-1.
    g = {}
    J, _ = piece()
    for i in range(leaves):
        for a in J:
            for b in J[a]:
                if a < b and 'h*' not in (a, b):
                    edge(g, (i, a), (i, b))
    if leaves == 2:
        edge(g, (0, 'h'), (1, 'h'))
    else:
        for j in range(leaves-3):
            edge(g, j, j+1)
        places = [0] + list(range(leaves-2)) + [leaves-3]
        for i, j in enumerate(places):
            edge(g, (i, 'h'), j)
    return relabel(g)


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
    """Independently check all simple cubic H of order at most ten,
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


# Additional tests for graphs built from cliques and cliques minus an edge.
# Multiedges are separate list entries.
def component_count(t, E, removed=()):
    g = {v: set() for v in range(t) if v not in removed}
    for a, b in E:
        if a in g and b in g:
            g[a].add(b)
            g[b].add(a)
    return len(list(comps(g, g)))


def is_forest(t, E, S):
    return (sum(u not in S and v not in S for u, v in E)
            == t - len(S) - component_count(t, E, S))


def pair_method(t, E):
    E = list(E)
    ans = set()
    c = component_count(t, E)
    while True:
        for i, j in combinations(range(len(E)), 2):
            overlap = set(E[i]) & set(E[j])
            if overlap:
                trial = [e for k, e in enumerate(E) if k not in (i, j)]
                if component_count(t, trial) == c:
                    E = trial
                    ans.add(min(overlap))
                    break
        else:
            break
    while True:
        for i, (a, _) in enumerate(E):
            trial = E[:i] + E[i+1:]
            if component_count(t, trial) == c:
                ans.add(a)
                E = trial
                break
        else:
            return ans


def skeletons(degrees):
    # In increasing order at each vertex, list its as yet unpaired
    # incidences to later vertices, allowing repetition.
    d = list(degrees)
    E = []

    def visit(i, start):
        if i == len(d):
            if component_count(i, E) == 1:
                yield list(E)
            return
        if d[i] == 0:
            yield from visit(i+1, i+2)
            return
        for j in range(start, len(d)):
            if d[j]:
                E.append((i, j))
                d[i] -= 1
                d[j] -= 1
                yield from visit(i, j)
                d[i] += 1
                d[j] += 1
                E.pop()

    yield from visit(0, 1)


def check_blocks(r, t, b, E):
    g, terminals = {}, []
    for i in range(t+b):
        for x, y in combinations(range(r + (i >= t)), 2):
            if i < t or (x, y) != (0, 1):
                edge(g, (i, x), (i, y))
        terminals.append([(i, x) for x in range(r if i < t else 2)])
    for i, j in E:
        edge(g, terminals[i].pop(), terminals[j].pop())
    assert not any(terminals) and all(len(N) == r for N in g.values())
    Q = [(i, j) for i, j in E if max(i, j) < t]
    f = next(k for k in range(t+1)
             if any(is_forest(t, Q, S) for S in combinations(range(t), k)))
    assert optimum(g, b+f) == b+f
    p = r//2 + 1
    groups = [set() for _ in range(p)]
    for i in range(t):
        group = next(C for C in groups
                     if sum((x == i and y in C) or (y == i and x in C)
                            for x, y in Q) <= 1)
        group.add(i)
    S = set(range(t)) - max(groups, key=len)
    assert is_forest(t, Q, S)
    assert len(S) <= t-(t+p-1)//p and b+len(S) <= 2*(b+f)
    choices = [S]
    if r == 3:
        approx = pair_method(t, Q)
        assert is_forest(t, Q, approx) and 2*len(approx) <= 3*f
        choices.append(approx)
    for chosen in choices:
        seeds = {(u, 0) for u in chosen} | {(u, 2) for u in range(t, t+b)}
        assert close(g, (), seeds) == set(g)
    return b+f


def block_tests():
    n = 0
    for r in (3, 4):
        for k in range(2, 5):
            for t in range(k+1):
                b = k-t
                for E in skeletons([r]*t + [2]*b):
                    check_blocks(r, t, b, E)
                    n += 1
    for r in (3, 4, 5, 6):
        p = r//2+1
        t = p*(1+r%2)
        E = list(combinations(range(p), 2))*2
        if r % 2:
            E = E + [(x+p, y+p) for x, y in E] + [(i, i+p) for i in range(p)]
        assert check_blocks(r, t, 0, E) == t-t//p
    for j in range(1, 6):
        g = graph([(i, i+1) for i in range(j-1)]
                  + [(i, i+a*j) for i in range(j) for a in (1, 2)])
        assert optimum(g, j) == j
    return n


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


def twin_start(g):
    # Auxiliary general-graph test. Use a minimal edge cover on the
    # nonisolated classes of size at least two.
    rest = set(g)
    groups = {}
    while rest:
        a = min(rest)
        C = {b for b in rest if g[b] - {a} == g[a] - {b}}
        rest -= C
        if len(C) >= 2:
            groups[a] = C
    heavy = set().union(*groups.values())
    E = [(a, b) for a, b in combinations(groups, 2) if b in g[a]]
    ends = {x for e in E for x in e}
    S = set()
    for a in set(groups) - ends:
        if groups[a] == set(g):
            S.add(a)
        else:
            S.add(min(g[a] - heavy))
    for e in list(E):
        if all(any(x in f for f in E if f != e) for x in e):
            E.remove(e)
    stars = graph(E)
    for star in comps(stars, ends):
        if len(star) == 2 and min(len(groups[a]) for a in star) == 2:
            S.add(min(a for a in star if len(groups[a]) == 2))
        else:
            a = max(star, key=lambda v: len(stars[v]))
            S.update((a, min(stars[a])))
    observed = S | nbr(g, S)
    assert len(observed) >= 3*len(S)
    assert all(len(C - observed) <= 1 for C in groups.values())
    O = close(g, (), S)
    while O != set(g):
        for v in g:
            post = close(g, O, [v])
            if len(post-O) >= 3:
                S.add(v)
                O = post
                break
        else:
            raise AssertionError('greedy phase stuck')
    assert close(g, (), S) == set(g) and 3*len(S) <= len(g)


def general_checks():
    answer = {}
    for n in range(3, 7):
        count = 0
        E = list(combinations(range(n), 2))
        for mask in range(1 << len(E)):
            g = graph(e for i, e in enumerate(E) if mask & (1 << i))
            if len(g) == n and len(list(comps(g, g))) == 1:
                twin_start(g)
                count += 1
        answer[n] = count
    return answer


def main():
    local = check_local()
    assert local == Counter(fort=98, replaceable=200, exception=8)
    print('Local labelled configurations:', dict(local), flush=True)
    check_piece()
    check_extra_port_edges()
    check_branching()
    stats = Counter()
    targeted(stats)
    print('Connected labelled general graphs:', general_checks(), flush=True)
    print('Small labelled block skeletons:', block_tests(), flush=True)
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
    print('360 leaves: 4318 vertices, 720 seeds, full closure (audit=False).', flush=True)
    print('Residual component counts:', residual_checks(stats), flush=True)
    print('Larger test graphs (two starts each):', random_large(stats), flush=True)
    print('Small cubic girth >= 5, order -> {optimum: BFS count}:',
          exact_small(stats), flush=True)
    print('Constructive moves:', dict(sorted(stats.items())), flush=True)


if __name__ == '__main__':
    main()
