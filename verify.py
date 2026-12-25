"""First check for the paper "Strong tournaments split into two monophonic interval sets, and hull sets of bipartite
tournaments".

This program knows only the definitions and nothing of the proofs.

  A path v1, v2, ..., vk of a directed graph follows the arcs. It is minimal if there is no arc from vi to vj with j > i + 1.
  A set S covers its own vertices and all vertices on minimal paths between two vertices of S.
  S is an interval set if it covers all vertices. S is a hull set if one gets all vertices by repeating this step.

Sets of vertices are written as whole numbers: the bit v stands for the vertex v.

Python 3, no packages:   python3 verify.py
"""
from itertools import combinations


def need(condition, text):
    if not condition:
        raise SystemExit("ERROR: " + text)


# ---------------------------------------------------------------------------------------- paths and covered vertices


def minimal_paths(n, out, report):
    """Calls report(path, its set of vertices) for every minimal path with at least two vertices. out[u] is the set of all
    vertices v with an arc u -> v."""

    def longer(path, vertices, closed):
        # closed: all vertices with an arc from a vertex of the path that is not the last one
        new = out[path[-1]] & ~closed & ~vertices
        for v in range(n):
            if new >> v & 1:
                report(path + [v], vertices | 1 << v)
                longer(path + [v], vertices | 1 << v, closed | out[path[-1]])

    for v in range(n):
        longer([v], 1 << v, 0)


def tables(n, out):
    """Two tables with an entry for every pair u, w: the set of all vertices on minimal paths between u and w, in either
    direction, and the same for shortest paths. (A shortest path is minimal.)"""
    minimal = [[0] * n for _ in range(n)]
    length = [[n + 1] * n for _ in range(n)]
    shortest = [[0] * n for _ in range(n)]

    def report(path, vertices):
        u, w = path[0], path[-1]
        minimal[u][w] |= vertices
        minimal[w][u] |= vertices
        if len(path) < length[u][w]:
            length[u][w], shortest[u][w] = len(path), 0
        if len(path) == length[u][w]:
            shortest[u][w] |= vertices

    minimal_paths(n, out, report)
    return minimal, [[shortest[u][w] | shortest[w][u] for w in range(n)] for u in range(n)]


SETS = {}


def sets_of_size(n, k):
    """All sets with k vertices, each with the list of its pairs."""
    if (n, k) not in SETS:
        SETS[n, k] = [(sum(1 << v for v in c), list(combinations(c, 2))) for c in combinations(range(n), k)]
    return SETS[n, k]


def interval_sets(n, table, k):
    """The interval sets with k vertices."""
    found = []
    for S, pairs in sets_of_size(n, k):
        covered = S
        for u, w in pairs:
            covered |= table[u][w]
        if covered == (1 << n) - 1:
            found.append(S)
    return found


def interval_number(n, table):
    return next(k for k in range(1, n + 1) if interval_sets(n, table, k))


def hull(n, table, S):
    while True:
        covered, members = S, [v for v in range(n) if S >> v & 1]
        for u, w in combinations(members, 2):
            covered |= table[u][w]
        if covered == S:
            return S
        S = covered


def hull_number(n, table):
    return next(k for k in range(1, n + 1) if any(hull(n, table, S) == (1 << n) - 1 for S, pairs in sets_of_size(n, k)))


# ---------------------------------------------------------------------------------------------------- tournaments


def is_strong(n, out):
    for start in range(n):
        seen, before = 1 << start, 0
        while seen != before:
            before = seen
            for v in range(n):
                if before >> v & 1:
                    seen |= out[v]
        if seen != (1 << n) - 1:
            return False
    return True


def with_cycle(n, number):
    """The arcs 0 -> 1 -> ... -> n-1 -> 0, and the bits of number give the directions of the other pairs. Every strong
    tournament with n vertices has a cycle through all vertices, so this gives all of them."""
    out = [1 << (i + 1) % n for i in range(n)]
    for i in range(n):
        for j in range(i + 2, n):
            if (i, j) != (0, n - 1):
                u, v = (i, j) if number & 1 else (j, i)
                out[u] |= 1 << v
                number >>= 1
    return out


def left_to_right(n, exceptions):
    """The vertices are 1, ..., n in the paper. All arcs go from smaller to larger numbers, except the given ones."""
    out = [sum(1 << j for j in range(i + 1, n)) for i in range(n)]
    for u, w in exceptions:
        need(u > w, "an arc from right to left")
        out[w - 1] &= ~(1 << u - 1)
        out[u - 1] |= 1 << w - 1
    return out


def numbers(S):
    """The vertices of a set, counted from 1 as in the paper."""
    return tuple(v + 1 for v in range(S.bit_length()) if S >> v & 1)


# ------------------------------------------------------------------------------------------------------ the checks


def small_orders():
    print("All strong tournaments with n vertices, each one at least once:\n")
    print("  n   tournaments   interval number   least interval set through    two disjoint     only shortest paths,")
    print("                    at most           a given vertex at most        interval sets    least set at most")
    for n in range(3, 8):
        everything, total = (1 << n) - 1, 2 ** (n * (n - 3) // 2)
        half = max(n // 2, 2)
        largest = largest_through = largest_shortest = split = 0
        for number in range(total):
            minimal, shortest = tables(n, with_cycle(n, number))
            largest = max(largest, interval_number(n, minimal))
            largest_shortest = max(largest_shortest, interval_number(n, shortest))
            k = through = 0
            while through != everything:
                k += 1
                for S in interval_sets(n, minimal, k):
                    through |= S
            largest_through = max(largest_through, k)
            parts = [S for k in range(2, half + 1) for S in interval_sets(n, minimal, k)]
            split += any((everything & ~S) in interval_sets(n, minimal, n - bin(S).count("1")) for S in parts)
        print("  %d %13d   %-17d %-29d %-16s %d" % (n, total, largest, largest_through, "always" if split == total else split, largest_shortest))
        need(largest == (n // 2 if n > 3 else 2), "Corollary 2, or the bound is not reached")
        need(largest_through == (n + 1) // 2, "Theorem 3, or the bound is not reached")
        need(split == (total if n > 3 else 0), "Theorem 1, the split into two interval sets")
        need(largest_shortest == {3: 2, 4: 2, 5: 3, 6: 3, 7: 4}[n], "the remark on shortest paths")


def extremal(n):
    """The tournament T_n of Theorem 4 as (list of names, arcs from right to left)."""
    blocks, j = divmod(n, 4)
    order = []
    for i in range(1, blocks + 1):
        order += ["a%d" % i, "b%d" % i, "c%d" % i] + (["e"] if i == 1 and j % 2 == 1 else []) + ["d%d" % i]
    order += ["f", "g"] if j >= 2 else []
    back = [("d%d" % i, "a%d" % i) for i in range(1, blocks + 1)] + [("a%d" % (i + 1), "d%d" % i) for i in range(1, blocks)]
    back += [("g", "d%d" % blocks)] if j >= 2 else []
    return order, [(order.index(u) + 1, order.index(w) + 1) for u, w in back]


def sharp_examples():
    print("\nThe tournaments T_n of Theorem 4:\n")
    for n in range(4, 15):
        order, back = extremal(n)
        out = left_to_right(n, back)
        need(len(order) == n and is_strong(n, out), "T_n is a strong tournament with n vertices")
        paths = []
        minimal_paths(n, out, lambda path, vertices: paths.append(tuple(v + 1 for v in path)))
        for v in range(1, n + 1):
            if order[v - 1][0] in "bcef":
                over = [(w, u) for u, w in back if w < v < u]
                need(len(over) == 1, "exactly one back arc jumps over a free vertex")
                need([p for p in paths if v in p[1:-1]] == [(over[0][0], v, over[0][1])], "the lemma on free vertices")
        table = tables(n, out)[0]
        need(interval_number(n, table) == n // 2, "the interval number of T_n")
        least = [[order[v - 1] for v in numbers(S)] for S in interval_sets(n, table, n // 2)]
        if n % 2 == 1:
            need(not any("b1" in S for S in least), "b_1 lies in no interval set with floor(n/2) vertices")
        print("  n = %2d   interval number %d   for example %s" % (n, n // 2, " ".join(least[0])))


def bipartite_tournaments():
    print("\nAll bipartite tournaments with parts of p and q vertices, F = set of sources and sinks:\n")
    print("  p + q   number   F empty,        hull number |F|   hull number |F| + 1")
    print("                   hull number 2")
    for n in range(2, 8):
        everything, count = (1 << n) - 1, [0, 0, 0]
        for p in range(1, n // 2 + 1):
            P = (1 << p) - 1
            for number in range(2 ** (p * (n - p))):
                out = [0] * n
                for i in range(p):
                    for j in range(p, n):
                        u, v = (i, j) if number & 1 else (j, i)
                        out[u] |= 1 << v
                        number >>= 1
                sinks = sum(1 << v for v in range(n) if out[v] == 0)
                sources = sum(1 << v for v in range(n) if not any(out[u] >> v & 1 for u in range(n)))
                F = sources | sinks
                size = bin(F).count("1")
                if F == 0:
                    case, formula = 0, 2
                elif F == everything or (sources and sinks and (F & P == F or F & P == 0)):
                    case, formula = 1, size
                else:
                    case, formula = 2, size + 1
                table = tables(n, out)[0]
                need(hull_number(n, table) == formula, "Theorem 6")
                if is_strong(n, out):
                    need(all(hull(n, table, S) == everything for S, pairs in sets_of_size(n, 2)), "two vertices of a strong one")
                count[case] += 1
        print("  %5d %8d   %-15d %-17d %d" % (n, sum(count), count[0], count[1], count[2]))


def examples():
    out = left_to_right(6, [(4, 1), (6, 4)])
    paths = []
    minimal_paths(6, out, lambda path, vertices: paths.append(tuple(v + 1 for v in path)))
    need((5, 6, 4, 1, 2) in paths, "the path in Figure 1")
    need({p for p in paths if set(p[1:-1]) & {2, 3, 5}} == {(1, 2, 4), (1, 3, 4), (4, 5, 6)}, "the vertices 2, 3, 5 in Figure 1")
    table = tables(6, out)[0]
    need(interval_number(6, table) == 3, "the interval number in Figure 1")
    need({(1, 4, 6), (2, 3, 5)} <= {numbers(S) for S in interval_sets(6, table, 3)}, "the interval sets in Figure 1")
    need((1, 4, 5) in {numbers(S) for S in interval_sets(6, table, 3)}, "the interval set 1, 4, 5")
    need(numbers(table[1][2] | table[1][5] | table[2][5]) == (1, 2, 3, 4, 6), "the complement 2, 3, 6 covers everything except 5")

    out = left_to_right(5, [(4, 1), (5, 2)])
    minimal, shortest = tables(5, out)
    need((2, 3) in {numbers(S) for S in interval_sets(5, minimal, 2)}, "the example for shortest paths, minimal paths")
    need(interval_number(5, shortest) == 3, "the example for shortest paths, shortest paths")

    for n in range(3, 10):
        out = left_to_right(n, [(u, w) for u in range(1, n + 1) for w in range(1, u - 1)])
        need((1, n) in {numbers(S) for S in interval_sets(n, tables(n, out)[0], 2)}, "a minimal path through all vertices")
    print("\nThe examples in the text are correct.")


small_orders()
sharp_examples()
bipartite_tournaments()
examples()
print("\nCONFIRMED")
