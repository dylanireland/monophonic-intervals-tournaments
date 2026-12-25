"""Second check for the paper "Strong tournaments split into two monophonic interval sets, and hull sets of bipartite
tournaments".

These are the proofs of Theorems 1, 3 and 6 as programs.

For a strong tournament with n >= 4 vertices the program builds two disjoint interval sets that together contain all
vertices, and for a given vertex it builds an interval set with at most ceil(n/2) vertices that contains it. With each set
it gives a list of paths that the proof names. For a bipartite tournament it builds a hull set of the size in Theorem 6, and
a list of paths that lead from this set to all vertices.

The results are tested against the definitions: every path in the list is a minimal path and joins two different vertices of
the set, and every vertex is in the set or on one of the paths. For hull sets the vertices of each path are added to the set
before the next path is tested. The program never makes a list of all minimal paths, so it also works for larger graphs.

It counts how often each case of the proofs occurs. Each case has to occur.

Python 3, no packages:   python3 second_check.py
"""
import random
from collections import Counter
from itertools import combinations

random.seed(20261224)
cases = Counter()


def need(condition, text):
    if not condition:
        raise SystemExit("ERROR: " + text)


# ------------------------------------------------------------------------------------------------- directed graphs


class Digraph:
    """beats[u] is the set of all vertices v with an arc from u to v. reverse has all arcs turned round."""

    def __init__(self, beats, reverse=None):
        self.beats = [frozenset(b) for b in beats]
        n = len(beats)
        self.reverse = reverse or Digraph([[u for u in range(n) if v in self.beats[u]] for v in range(n)], self)

    def arc(self, u, v):
        return v in self.beats[u]


def reached(T, U, start):
    """All vertices of U that can be reached from start inside U."""
    found, new = {start}, [start]
    while new:
        more = (T.beats[new.pop()] & U) - found
        found |= more
        new.extend(more)
    return found


def is_strong(T, U):
    if len(U) < 2:
        return True
    v = min(U)
    return len(reached(T, U, v)) == len(U) == len(reached(T.reverse, U, v))


def is_minimal_path(T, path):
    n = len(path)
    return (len(set(path)) == n and all(T.arc(path[i], path[i + 1]) for i in range(n - 1))
            and not any(T.arc(path[i], path[j]) for i in range(n) for j in range(i + 2, n)))


def flipped(result):
    """A set and paths that were found in the reversed graph."""
    S, paths = result
    return S, [p[::-1] for p in paths]


# ----------------------------------------------------------------------------------------- minimal cuts (Section 3)


def first_component(T, U):
    """The strong component of the tournament T[U] from which all arcs to the other components go out. It contains the
    vertices with the largest number of outgoing arcs."""
    v = max(sorted(U), key=lambda u: len(T.beats[u] & U))
    return frozenset(reached(T.reverse, U, v))


def is_cut(T, U, X):
    return len(U) - len(X) >= 2 and not is_strong(T, U - X)


def is_minimal_cut(T, U, X):
    return is_cut(T, U, X) and not any(is_cut(T, U, X - {x}) for x in X)


def find_minimal_cut(T, U):
    """Start with the complement of two vertices and take out vertices as long as the rest is a cut."""
    X = U - frozenset(random.sample(sorted(U), 2))
    while True:
        for x in random.sample(sorted(X), len(X)):
            if is_cut(T, U, X - {x}):
                X = X - {x}
                break
        else:
            return X


class Cut:
    """T[U] without X has the first component A, the last component Z, and M in between."""

    def __init__(self, T, U, X):
        rest = U - X
        self.T, self.U, self.X = T, U, X
        self.A, self.Z = first_component(T, rest), first_component(T.reverse, rest)
        self.M = rest - self.A - self.Z
        need(not self.A & self.Z, "a cut leaves at least two components")

    def dual(self):
        return Cut(self.T.reverse, self.U, self.X)

    def plus(self, x):
        """A+(x), the vertices of A that x dominates. It is not empty."""
        result = sorted(self.T.beats[x] & self.A)
        need(result, "every vertex of a minimal cut has an arc to A")
        return result

    def minus(self, x):
        """Z-(x), the vertices of Z that dominate x."""
        return self.dual().plus(x)

    def R(self, x, s):
        """A shortest path in T[A] from A+(x) to s, found backwards from s."""
        goal, following, layer = set(self.plus(x)), {s: None}, [s]
        while not goal.intersection(layer):
            layer = [(u, v) for v in layer for u in sorted(self.A) if self.T.arc(u, v)]
            layer = {u: v for u, v in layer if u not in following}
            following.update(layer)
            layer = list(layer)
        path = [random.choice([u for u in layer if u in goal])]
        while path[-1] != s:
            path.append(following[path[-1]])
        return path

    def L(self, x, t):
        """A shortest path in T[Z] from t to Z-(x)."""
        return self.dual().R(x, t)[::-1]

    def link(self, x, s, w):
        """Rows 1, 4 and 5 of Table 1: a path between s in A and w in M or Z. It contains x and the vertices of R_x(s), and
        those of L_x(w) if w is in Z. For w = x it is the end of the path in row 1. Rows 2 and 3 are dual to 4 and 5."""
        T = self.T
        if w == x:
            return [x] + self.R(x, s)
        if w in self.Z:
            return self.L(x, w) + [x] + self.R(x, s)                                    # row 1
        if T.arc(w, x):
            return [w, x] + self.R(x, s)                                                # row 4
        return [w, random.choice(self.minus(x)), x] + self.R(x, s)                      # row 5

    def parts(self, x):
        """The lemma on A*(x) and A'(x). The answer has the form (A*(x), f), (A'(x), paths). The paths cover A. If A+(x) is
        covered and w is a vertex of the interval set that is x or in M or Z, then the paths f(w) cover the rest of A."""
        T, A, plus = self.T, self.A, set(self.plus(x))
        if len(A) == 1:
            cases["Lemma 10, a = 1"] += 1
            return (frozenset(), lambda w: []), (A, [])
        if len(A) > 3:
            cases["Lemma 10, a >= 4"] += 1
            star, prime = random.sample(split(T, A), 2)
            if not plus & prime[0]:
                star, prime = prime, star
            return (star[0], lambda w: star[1]), prime
        away = sorted(A - plus)
        cases["Lemma 10, a = 3, %d outside A+(x)" % len(away)] += 1
        if len(away) < 2:
            s = away[0] if away else random.choice(sorted(A))
        else:
            s = away[0] if T.arc(away[1], away[0]) else away[1]
            need(set(self.R(x, s)) == A, "property P4")
        need(plus | set(self.R(x, s)) == A and plus & (A - {s}), "the choice of s")
        return (frozenset([s]), lambda w: [self.link(x, s, w)]), triangle(T, A, A - {s})

    def dual_parts(self, x):
        """The same for Z*(x) and Z'(x)."""
        (S, f), prime = self.dual().parts(x)
        return (S, lambda w: [p[::-1] for p in f(w)]), flipped(prime)


def triangle(T, U, pair):
    """Two vertices of a directed triangle, and the path that covers the third one."""
    u, w = sorted(pair)
    v, = U - pair
    return frozenset(pair), [[u, v, w] if T.arc(u, v) else [w, v, u]]


# ------------------------------------------------------------------------------------------------- Theorem 1 (Section 4)


def split(T, U):
    """Two disjoint interval sets that together contain all vertices of U, each one with a list of paths."""
    return split_by_cut(Cut(T, U, find_minimal_cut(T, U)))


def dual_split(c):
    return [flipped(part) for part in split_by_cut(c.dual())]


def split_by_cut(c):
    """The same for any minimal cut."""
    X, M = sorted(c.X), c.M
    above = [x for x in X if all(c.T.arc(x, y) for y in M)] if M or len(c.Z) >= 4 else []
    below = [x for x in X if all(c.T.arc(y, x) for y in M)] if M or len(c.A) >= 4 else []
    if above and (not below or random.random() < 0.5):
        return case_1(c, random.choice(above))
    if below:
        return dual_split(c)
    return case_2(c, random.choice(X)) if M else case_3(c)


def case_1(c, x):
    M, X = c.M, c.X
    (A1, f), (A2, PA) = c.parts(x)
    (Z1, g), (Z2, PZ) = c.dual_parts(x)
    q, s = min(Z2.intersection(c.minus(x))), min(A2)
    one = PZ + [[x, v, q] for v in M.union(c.plus(x))] + f(x)                           # row 7
    if M:
        cases["Theorem 1, case 1, M not empty"] += 1
        y = random.choice(sorted(M))
        two = PA + [c.link(w, s, y) for w in X]
        two += [[y, v, x] + c.R(x, s) for v in c.minus(x)] + g(y)                       # row 5
    else:
        cases["Theorem 1, case 1, M empty"] += 1
        two = PA + g(None) + [c.link(w, s, min(Z1)) for w in X]
    return [(A1 | Z2 | X, one), (A2 | Z1 | M, two)]


def case_2(c, x):
    T, M, X, plus, minus = c.T, c.M, c.X, c.plus(x), c.minus(x)
    lower = sorted(y for y in M if T.arc(y, x))
    upper = sorted(M.difference(lower))
    need(lower and upper, "both parts of M are not empty")
    (A1, f), (A2, PA) = c.parts(x)
    (Z1, g), (Z2, PZ) = c.dual_parts(x)
    p, q, s, t = min(A2.intersection(plus)), min(Z2.intersection(minus)), min(A2), min(Z2)
    arcs = [(y, y1) for y in lower for y1 in upper if T.arc(y, y1)]
    if arcs:
        cases["Theorem 1, case 2 (a)"] += 1
        y, y1 = random.choice(arcs)
        one = PA + PZ + [c.link(w, s, t) for w in X if w != x]
        one += [[p, v, x] for v in lower] + [[x, v, q] for v in upper]                  # rows 6 and 7
        two = [[y1, u, x, w, y] for u in minus for w in plus] + f(y) + g(y)
        return [(A2 | Z2 | {x}, one), (A1 | Z1 | M | (X - {x}), two)]
    cases["Theorem 1, case 2 (b)"] += 1
    y, y1 = random.choice(lower), random.choice(upper)
    one = PZ + [c.L(x, t) + [x, v, y] for v in plus] + f(y) + [[q, x, v, y] for v in upper]                # row 3
    two = PA + [c.link(w, s, y1) for w in X] + [[y1, v, x] + c.R(x, s) for v in minus] + g(y1)             # row 5
    two += [[y1, v, x, p] for v in lower]
    return [(A1 | Z2 | X.union(lower), one), (A2 | Z1.union(upper), two)]


def case_3(c):
    T, A, Z, X, a, z = c.T, c.A, c.Z, c.X, len(c.A), len(c.Z)
    need(not c.M and {a, z} <= {1, 3}, "only small sets A and Z are left")
    if a == z == 1:
        cases["Theorem 1, case 3 (a)"] += 1
        (p,), (q,) = A, Z
        x, x1 = next((u, v) for u in X for v in X if T.arc(u, v))
        return [(A | Z, [[q, v, p] for v in X]), (X, [[x1, p, q, x]])]
    single = [x for x in sorted(X) if a == 3 and len(c.plus(x)) == 1]
    if single:
        cases["Theorem 1, case 3 (b), z = %d" % z] += 1
        x = random.choice(single)
        (A1, f), (A2, PA) = c.parts(x)
        (Z1, g), (Z2, PZ) = c.dual_parts(x)
        (p,), (s,) = c.plus(x), A1
        one = PA + [[p, v, x] for v in c.minus(x)] + g(x)                               # row 6
        return [(A2 | Z1 | X, one), (A1 | Z2, PZ + [c.link(w, s, min(Z2)) for w in X])]
    if a == 1 or z == 3 and any(len(c.minus(x)) == 1 for x in X):
        return dual_split(c)
    if z == 3:
        cases["Theorem 1, case 3 (c)"] += 1
        x = random.choice(sorted(X))
        plus, minus = c.plus(x), c.minus(x)
        p, p1 = next((u, v) for u in plus for v in plus if T.arc(u, v))
        q1, q = next((u, v) for u in minus for v in minus if T.arc(u, v))
        (r,), (t,) = A - {p, p1}, Z - {q, q1}
        one = [c.link(w, p, q) for w in X if w != x] + [[x, v, q] for v in plus] + [[p, v, x] for v in minus]
        one += [[p, p1, r, x]] if T.arc(r, x) else []
        one += [[x, t, q1, q]] if T.arc(x, t) else []
        two = triangle(T, A, A - {p})[1] + triangle(T, Z, Z - {q})[1] + [c.link(x, p1, q1)]
        return [(frozenset([x, p, q]), one), ((A | Z | X) - {x, p, q}, two)]
    q, = Z
    outside = [r for r in sorted(A) if not any(T.arc(x, r) for x in X)]
    if not outside:
        cases["Theorem 1, case 3 (d), first part"] += 1
        two = []
        for x in X:
            w1, w = next((u, v) for u in c.plus(x) for v in c.plus(x) if T.arc(u, v))
            two.append([w, q, x, w1])
        return [(X | Z, [[x, v, q] for x in X for v in c.plus(x)]), (A, two)]
    cases["Theorem 1, case 3 (d), second part"] += 1
    r, = outside
    p, = A & T.beats[r]
    p1, = A - {r, p}
    x = random.choice(sorted(X))
    return [(X | {p}, [[p, q, x], [p, p1, r, x]]), (frozenset([p1, r, q]), triangle(T, A, A - {p})[1] + [c.link(w, p1, q) for w in X])]


# ------------------------------------------------------------------------------------------------- Theorem 3 (Section 5)


def half(T, U):
    """Corollary 2: the smaller one of the two sets."""
    return min(split(T, U), key=lambda part: len(part[0]))


def through(T, U, v):
    """An interval set with at most ceil(n/2) vertices that contains v."""
    n = len(U)
    if n == 1:
        return U, []
    if n == 3:
        return triangle(T, U, {v, random.choice(sorted(U - {v}))})
    if n == 4:
        cases["Theorem 3, n = 4"] += 1
        return next(part for part in split(T, U) if v in part[0])
    if n % 2 == 1 or is_strong(T, U - {v}):
        cases["Theorem 3, n odd" if n % 2 == 1 else "Theorem 3, n even, T - v strong"] += 1
        S, paths = half(T, U if n % 2 == 1 else U - {v})
        return S | {v}, paths
    c = Cut(T, U, frozenset([v]))
    alpha, zeta, mu = len(c.A) % 2, len(c.Z) % 2, len(c.M)
    if mu >= alpha + zeta + 1:
        cases["Theorem 3, set (I1)"] += 1
        p, q = random.choice(c.plus(v)), random.choice(c.minus(v))
        SA, PA = through(T, c.A, p)
        SZ, PZ = through(T, c.Z, q)
        return SA | SZ | {v}, PA + PZ + [[p, y, v] if T.arc(y, v) else [v, y, q] for y in c.M]              # rows 6 and 7
    need(mu == alpha + zeta - 1, "the number of vertices of M")
    if zeta == 1 and all(T.arc(y, v) for y in c.M):
        cases["Theorem 3, set (I2)"] += 1
        return second_set(c, v)
    cases["Theorem 3, set (I3)"] += 1
    return flipped(second_set(c.dual(), v))


def second_set(c, v):
    """The set (I2)."""
    need(all(c.T.arc(y, v) for y in c.M), "condition of (I2)")
    p = random.choice(c.plus(v))
    SA, PA = through(c.T, c.A, p)
    if len(c.Z) >= 4:
        Z0, PZ = half(c.T, c.Z)
    else:
        (Z0, g), prime = c.dual_parts(v)
        PZ = g(v)
    return SA | Z0 | {v}, PA + [[p, y, v] for y in c.M.union(c.minus(v))] + PZ          # row 6


# ------------------------------------------------------------------------ hull sets of bipartite tournaments (Section 7)


class Bipartite:
    """A bipartite tournament B with the parts P and Q. The set found grows by minimal paths between two of its vertices."""

    def __init__(self, B, P):
        self.B, self.P, self.Q = B, frozenset(P), frozenset(range(len(B.beats))) - frozenset(P)
        self.U = self.P | self.Q
        self.sources = {v for v in self.U if not B.reverse.beats[v]}
        self.sinks = {v for v in self.U if not B.beats[v]}
        # strong components, no arc goes from a later to an earlier one: earlier components reach more vertices
        reach = {v: reached(B, self.U, v) for v in self.U}
        parts = {frozenset(u for u in reach[v] if v in reach[u]) for v in self.U}
        self.components = sorted(parts, key=lambda C: -len(reach[min(C)]))
        self.place = {v: i for i, C in enumerate(self.components) for v in C}

    def start(self, S):
        self.found, self.paths = set(S), []

    def add(self, path):
        self.found.update(path)
        self.paths.append(path)

    def shortest(self, U, u, w):
        before, layer = {u: None}, [u]
        while w not in before:
            layer = [(v, x) for v in layer for x in sorted(self.B.beats[v] & U)]
            layer = {x: v for v, x in layer if x not in before}
            before.update(layer)
            layer = list(layer)
        path = [w]
        while path[-1] != u:
            path.append(before[path[-1]])
        return path[::-1]

    def fill(self, C):
        """The lemma on strong bipartite tournaments, for the component C. The set contains two vertices of C."""
        B = self.B
        while not C <= self.found:
            S, R = sorted(C & self.found), sorted(C - self.found)
            leaving = (self.shortest(C, u, w) for u in S for w in S if u != w)
            path = next((p for p in leaving if not self.found.issuperset(p)), None)
            if path is None:
                dominated = [w for w in R if any(B.arc(u, w) for u in S)]               # R_1
                dominating = [w for w in R if any(B.arc(w, u) for u in S)]              # R_2
                need(set(dominated + dominating) == set(R), "S meets both parts")
                both = [w for w in dominated if w in dominating]
                if both:
                    w = both[0]
                    path = [next(u for u in S if B.arc(u, w)), w, next(u for u in S if B.arc(w, u))]
                else:
                    w, w1 = next((w, w1) for w in dominated for w1 in dominating if B.arc(w, w1))
                    p, q = next((p, q) for p in S for q in S if B.arc(p, q) and (p in self.P) == (w in self.P))
                    path = [q, w, w1, p]
                    cases["strong bipartite, path with 4 vertices"] += 1
            self.add(path)

    def fill_component(self, x, other):
        """The lemma on components: the set contains x and another vertex in the same part. The component of x is not trivial."""
        C = self.components[self.place[x]]
        need(len(C) > 1, "the component is not trivial")
        if self.place[other] > self.place[x]:
            self.add([x, min(self.B.beats[x] & C), other])
        elif self.place[other] < self.place[x]:
            self.add([other, min(self.B.reverse.beats[x] & C), x])
        self.fill(C)

    def between(self, vertices, before, after):
        """Adds v by a path u, v, w with u in before and w in after."""
        for v in sorted(vertices - self.found):
            self.add([min(self.B.reverse.beats[v] & before), v, min(self.B.beats[v] & after)])

    def hull_set(self):
        """Theorem 6: a hull set, the paths that lead to all vertices, and the number in the theorem."""
        B, P, Q, F, C = self.B, self.P, self.Q, self.sources | self.sinks, self.components
        if not F:
            if len(C) == 1:
                cases["hull (a), strong"] += 1
                S = random.sample(sorted(self.U), 2)
                self.start(S)
                self.fill(C[0])
            else:
                cases["hull (a), not strong"] += 1
                S = [min(C[0] & P), min(C[-1] & P)]
                self.start(S)
                self.fill_component(S[0], S[1])
                self.fill_component(S[1], S[0])
                self.between(self.U, C[0], C[-1])
            return S, self.paths, 2
        self.start(F)
        if F == self.U:
            cases["hull (b), all vertices in F"] += 1
            return F, [], len(F)
        if self.sources and self.sinks and (F <= P or F <= Q):
            cases["hull (b), sources and sinks in the same part"] += 1
            self.between(Q if F <= P else P, self.sources, self.sinks)
            self.between(self.U, self.found, self.found)
            return F, self.paths, len(F)
        if not self.sources:
            S, paths, size = Bipartite(B.reverse, P).hull_set()
            return S, flipped((S, paths))[1], size
        if self.sources <= Q:
            return Bipartite(B, Q).hull_set()
        cases["hull (c), sources and sinks" if self.sinks else "hull (c), only sources"] += 1
        need(self.sources <= P and not self.sinks & P, "sources in P, no sinks in P")
        p = min(self.sources)
        last = max((K for K in C if K & P), key=C.index)
        x = random.choice(sorted(last & P))
        need(x not in F, "x is not a source")
        self.start(F | {x})
        for v in sorted(Q - self.sinks):
            if v in last:
                self.fill_component(x, p)
        self.between(Q - self.sinks, {p}, {x})
        self.between(P, self.found, self.found)
        return F | {x}, self.paths, len(F) + 1


def is_convex(B, S):
    """Is there a path with at least one inner vertex, all of them outside S, between two vertices u, w of S without an arc
    u -> w? The shortest such path is minimal. If there is none, S is convex."""
    outside = frozenset(range(len(B.beats))) - S
    return not any(u != w and not B.arc(u, w) and w in reached(B, outside | {u, w}, u) for u in S for w in S)


# --------------------------------------------------------------------------------------- the tests of the results


def check(T, result, largest, contains=None):
    S, paths = result
    covered = set(S)
    for path in paths:
        need(is_minimal_path(T, path), "not a minimal path: %r" % (path,))
        need(path[0] != path[-1] and path[0] in S and path[-1] in S, "a path that does not end in the set")
        covered.update(path)
    need(covered == set(range(len(T.beats))), "a vertex is not covered")
    need(len(S) <= largest, "the set is too large")
    need(contains is None or contains in S, "the given vertex is missing")


def test_split(T, result):
    n = len(T.beats)
    (S1, paths1), (S2, paths2) = result
    need(not S1 & S2 and len(S1) + len(S2) == n, "two disjoint sets that contain all vertices")
    check(T, (S1, paths1), n)
    check(T, (S2, paths2), n)


def all_minimal_cuts(T, U):
    subsets = (frozenset(X) for k in range(1, len(U) - 1) for X in combinations(sorted(U), k))
    return [X for X in subsets if is_minimal_cut(T, U, X)]


def test_tournament(T, cuts):
    n = len(T.beats)
    U = frozenset(range(n))
    v = random.randrange(n)
    check(T, through(T, U, v), (n + 1) // 2, v)
    if n >= 4:
        test_split(T, split(T, U))
        for X in cuts:
            test_split(T, split_by_cut(Cut(T, U, X)))
            if len(X) == 1:
                check(T, through(T, U, min(X)), (n + 1) // 2, min(X))


def test_bipartite(B, P):
    U = frozenset(range(len(B.beats)))
    S, paths, size = Bipartite(B, P).hull_set()
    need(len(set(S)) == len(S) == size, "the size of the hull set")
    found = set(S)
    for path in paths:
        need(is_minimal_path(B, path), "not a minimal path: %r" % (path,))
        need(path[0] != path[-1] and path[0] in found and path[-1] in found, "a path that does not end in the set")
        found.update(path)
    need(found == U, "not a hull set")
    # no smaller hull set: every hull set contains F, and F is convex if the theorem asks for one more vertex
    F = frozenset(v for v in U if not B.beats[v] or not B.reverse.beats[v])
    need(F <= set(S), "the hull set contains all sources and sinks")
    need(size == len(F) or size == 2 and not F or size == len(F) + 1 and F != U and is_convex(B, F), "the lower bound")


# ------------------------------------------------------------------------------------------------------- examples


def with_cycle(n, number):
    """The tournament on 0, ..., n-1 with the arcs 0 -> 1 -> ... -> n-1 -> 0. The bits of number orient the other pairs."""
    beats = [{(i + 1) % n} for i in range(n)]
    for i in range(n):
        for j in range(i + 2, n):
            if (i, j) != (0, n - 1):
                beats[i if number & 1 else j].add(j if number & 1 else i)
                number >>= 1
    return Digraph(beats)


def nearly_transitive(n, chance):
    """All arcs from left to right, except that each arc is turned round with the given probability."""
    beats = [set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            u, v = (j, i) if random.random() < chance else (i, j)
            beats[u].add(v)
    return Digraph(beats)


def with_cut(a, z, mu, k):
    """Random strong parts A and Z, arcs A -> M -> Z and A -> Z, and k more vertices X with random arcs."""
    parts = []
    for size in (a, z):
        while True:
            part = nearly_transitive(size, random.choice([0.15, 0.3, 0.5]))
            if is_strong(part, frozenset(range(size))):
                break
        parts.append(part)
    n = a + mu + z + k
    beats = [set() for _ in range(n)]
    weights = random.random(), random.random()
    for v in range(n):
        for u in range(v):
            if v < a:
                forward = parts[0].arc(u, v)
            elif v < a + mu + z:
                forward = parts[1].arc(u - a - mu, v - a - mu) if u >= a + mu else (u < a or v >= a + mu or random.random() < 0.5)
            else:
                forward = random.random() < (weights[0] if u < a else weights[1] if a + mu <= u < a + mu + z else 0.5)
            beats[u if forward else v].add(v if forward else u)
    return Digraph(beats), frozenset(range(a + mu + z, n))


def bipartite(p, q, forward):
    """The parts are 0, ..., p-1 and p, ..., p+q-1. forward(u, v) decides about u in the first and v in the second part."""
    beats = [set() for _ in range(p + q)]
    for u in range(p):
        for v in range(p, p + q):
            s, t = (u, v) if forward(u, v) else (v, u)
            beats[s].add(t)
    return Digraph(beats)


def main():
    for n in range(3, 8):
        total = 2 ** (n * (n - 3) // 2)
        step = 1 if n < 7 else 13
        for number in range(0, total, step):
            T = with_cycle(n, number)
            test_tournament(T, all_minimal_cuts(T, frozenset(range(n))))
        print("tournaments, n = %d: %d of %d with a marked cycle through all vertices, every minimal cut" % (n, len(range(0, total, step)), total))

    count = 0
    while count < 1500:
        a, z = random.choice([1, 1, 3, 3, 3, 4, 5, 6, 7, 8]), random.choice([1, 1, 3, 3, 3, 4, 5, 6, 7, 8])
        mu, k = random.choice([(0, 1), (0, 1), (0, 2), (1, 1), (0, 3), (1, 2), (1, 2), (2, 1), (2, 1), (3, 1), (2, 2)])
        if a + z + mu + k < 4:
            continue
        T, X = with_cut(a, z, mu, k)
        U = frozenset(range(len(T.beats)))
        if is_strong(T, U) and is_minimal_cut(T, U, X):
            test_tournament(T, [X])
            count += 1
    print("tournaments: %d random ones with a given minimal cut, at most 20 vertices" % count)

    count, largest = 0, 0
    while count < 150:
        n = random.randint(8, 60)
        T = nearly_transitive(n, random.choice([2 / n, 4 / n, 0.1, 0.3, 0.5]))
        if is_strong(T, frozenset(range(n))):
            test_tournament(T, [])
            count, largest = count + 1, max(largest, n)
    print("tournaments: %d random ones with 8 to %d vertices" % (count, largest))

    count = 0
    for n in range(2, 7):
        for p in range(1, n):
            for number in range(2 ** (p * (n - p))):
                test_bipartite(bipartite(p, n - p, lambda u, v: number >> (u * (n - p) + v - p) & 1), range(p))
                count += 1
    print("bipartite tournaments: all %d with at most 6 vertices" % count)

    for count in range(1, 1201):
        p, q = random.randint(1, 12), random.randint(1, 12)
        place = [random.random() for _ in range(p + q)]
        chance = random.choice([0.01, 0.03, 0.1, 0.3, 0.5])
        test_bipartite(bipartite(p, q, lambda u, v: (place[u] < place[v]) != (random.random() < chance)), range(p))
        # a first, a middle and a last group: all arcs between two groups go to the later one, the others are random
        group = [random.choice([0, 0, 1, 2, 2]) for _ in range(p + q)]
        test_bipartite(bipartite(p, q, lambda u, v: (group[u], random.random()) < (group[v], 0.5)), range(p))
    print("bipartite tournaments: %d random ones with at most 24 vertices" % (2 * count))

    names = ["Lemma 10, a = 1", "Lemma 10, a = 3, 0 outside A+(x)", "Lemma 10, a = 3, 1 outside A+(x)",
             "Lemma 10, a = 3, 2 outside A+(x)", "Lemma 10, a >= 4", "Theorem 1, case 1, M not empty",
             "Theorem 1, case 1, M empty", "Theorem 1, case 2 (a)", "Theorem 1, case 2 (b)", "Theorem 1, case 3 (a)",
             "Theorem 1, case 3 (b), z = 1", "Theorem 1, case 3 (b), z = 3", "Theorem 1, case 3 (c)",
             "Theorem 1, case 3 (d), first part", "Theorem 1, case 3 (d), second part", "Theorem 3, n odd", "Theorem 3, n = 4",
             "Theorem 3, n even, T - v strong", "Theorem 3, set (I1)", "Theorem 3, set (I2)", "Theorem 3, set (I3)",
             "hull (a), strong", "hull (a), not strong", "strong bipartite, path with 4 vertices", "hull (b), all vertices in F",
             "hull (b), sources and sinks in the same part", "hull (c), only sources", "hull (c), sources and sinks"]
    need(sorted(names) == sorted(cases), "the list of cases: %r" % sorted(set(names) ^ set(cases)))
    print("\ncase of the proofs                              number of times")
    for name in names:
        print("%-47s %d" % (name, cases[name]))
    print("\nCONFIRMED")


main()
