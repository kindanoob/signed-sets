"""Checks for "Signed sets that avoid one scalar product" (see PROOF.md)

Python 3.6 or newer, no other packages. Run:  python check.py
Only whole numbers are used. Steps 1 to 6 are complete checks of small cases,
steps 7 and 8 are tests with random collections.
"""
import random
from itertools import combinations, product

SIGNS = list(product((1, -1), repeat=3))


def choose3(n):
    return n * (n - 1) * (n - 2) // 6


def vectors(n, signs=SIGNS):
    """All signed triples on n positions, as tuples with entries 1, -1, 0."""
    out = []
    for triple in combinations(range(n), 3):
        for s in signs:
            v = [0] * n
            for i, e in zip(triple, s):
                v[i] = e
            out.append(tuple(v))
    return out


def clash(u, v):
    return sum(a * b for a, b in zip(u, v)) == -2


def largest(vecs):
    """Size of a largest family without the product -2 (branch and bound).

    The remaining vectors are put into groups in which every two have the product -2. A family
    can take at most one from each group, so the number of groups is a limit.
    """
    N = len(vecs)
    ok = [0] * N
    for i in range(N):
        for j in range(N):
            if i != j and not clash(vecs[i], vecs[j]):
                ok[i] |= 1 << j
    best = 0

    def visit(left, size):
        nonlocal best
        best = max(best, size)
        order, rest, groups = [], left, 0
        while rest:
            groups += 1
            here = rest
            while here:
                bit = here & -here
                v = bit.bit_length() - 1
                order.append((groups, v))
                rest ^= bit
                here = (here ^ bit) & ~ok[v]
        for limit, v in reversed(order):
            if size + limit <= best:
                return
            visit(left & ok[v], size + 1)
            left ^= 1 << v

    visit((1 << N) - 1, 0)
    return best


def choose(n, k):
    if k < 0 or n < k:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def push(patterns, i, to=1):
    """The push at place i: change the sign at i to `to`, unless the result is there already."""
    out = set()
    for x in patterns:
        y = x[:i] + (to,) + x[i + 1:]
        out.add(x if y in patterns else y)
    return out


def check_push_on_common_places(size):
    """Lemma 7, first half: P pushed to plus and Q pushed to minus stay disjoint."""
    pts = list(product((1, -1), repeat=size))
    for where in product((0, 1, 2), repeat=len(pts)):
        P = {x for x, w in zip(pts, where) if w == 1}
        Q = {x for x, w in zip(pts, where) if w == 2}
        for i in range(size):
            if push(P, i) & push(Q, i, -1):
                return False
    return True


def check_push_and_restriction():
    """Lemma 7, second half, for all sets of patterns on 3 places and all S."""
    pts = list(product((1, -1), repeat=3))
    for mask in range(256):
        A = {x for i, x in enumerate(pts) if mask >> i & 1}
        for size in (1, 2, 3):
            for S in combinations(range(3), size):
                for i in range(3):
                    after = {tuple(x[j] for j in S) for x in push(A, i)}
                    before = {tuple(x[j] for j in S) for x in A}
                    if not after <= (push(before, S.index(i)) if i in S else before):
                        return False
    return True


def random_family(n, k, D):
    """A random family of signed k-sets without the product -D that cannot be extended."""
    pool = []
    for t in combinations(range(n), k):
        for s in product((1, -1), repeat=k):
            v = [0] * n
            for i, e in zip(t, s):
                v[i] = e
            pool.append(tuple(v))
    random.shuffle(pool)
    if random.random() < 0.6:
        pool.sort(key=lambda v: v.count(-1) * random.choice((0, 1, 1)))
    fam = []
    for v in pool:
        if all(sum(a * b for a, b in zip(u, v)) != -D for u in fam):
            fam.append(v)
    return fam


def check_whole_push(n, k, D):
    """Push until nothing changes. Property (1) must hold and the size must stay."""
    fam = set(random_family(n, k, D))
    size = len(fam)
    while True:
        old = fam
        for i in range(n):
            fam = {v for v in fam if v[i] != -1} | push({v for v in fam if v[i] != 0}, i)
        if fam == old:
            break
    for u, v in combinations(fam, 2):
        common = [(a, b) for a, b in zip(u, v) if a and b]
        if len(common) == D and all(a != b for a, b in common):
            return False
    return len(fam) == size


def code(q, k, D):
    """Reed-Solomon code: polynomials of degree at most D at k places, q prime."""
    return [tuple(sum(c * pow(x, e, q) for e, c in enumerate(f)) % q for x in range(k))
            for f in product(range(q), repeat=D + 1)]


def check_code(q, k, D, rounds):
    """Class sizes (5), the count of lonely pairs (a sharper form of (7)), a consequence of (8)
    (the unions have at most D - 1 elements) and the count after (8) on a small code. Returns the
    number of pairs that were not lonely."""
    words = code(q, k, D)
    places = range(k)
    d_sets = list(combinations(places, D))
    classes = {}
    for S in d_sets:
        for w, v in enumerate(words):
            classes.setdefault((S, tuple(v[i] for i in S)), []).append(w)
    if any(len(c) != q for c in classes.values()):
        raise SystemExit("WRONG: (5)")

    def others(w, S):
        return [u for u in classes[S, tuple(words[w][i] for i in S)] if u != w]
    subsets = [frozenset(x) for r in range(1, k + 1) for x in combinations(places, r)]
    not_lonely = 0
    for turn in range(rounds):
        G = [{frozenset()} for _ in words]
        centre = random.choice(words)
        agree = [sum(a == b for a, b in zip(v, centre)) for v in words]
        order = list(range(len(words)))
        random.shuffle(order)
        if turn % 3 == 0:          # empty supports around one centre
            for w in order:
                if D <= agree[w] < k:
                    G[w] = set()
            order.sort(key=lambda w: -agree[w])
        special = set(random.sample(places, D - 1))
        for w in order:
            if not G[w]:
                continue
            todo = sorted(subsets, key=lambda x: not x <= special) if turn % 3 == 1 else subsets
            for X in todo:
                if all(X - {i} in G[w] for i in X) and not any(
                        X <= set(S) and any(frozenset(S) - X in G[u] for u in others(w, S))
                        for S in d_sets):
                    G[w].add(X)

        def lacking(w, j):
            return choose(k, j) - sum(len(x) == j for x in G[w])
        for a in range(D // 2 + 1, D + 1):
            lonely = 0
            for w in range(len(words)):
                H = []
                for X in G[w]:
                    if len(X) == a:
                        if any(X <= set(S) and not any(X in G[u] for u in others(w, S)) for S in d_sets):
                            lonely += 1
                        else:
                            H.append(X)
                not_lonely += len(H)
                if H and (a == D or any(len(x | y) > D - 1 for x, y in combinations(H, 2))
                          or lacking(w, D - a) * (D - a) < len(H) * (k - a)):
                    raise SystemExit("WRONG: (8) or the count after it")
            if (q - 1) * lonely > choose(k - D + a, a) * sum(lacking(w, D - a) for w in range(len(words))):
                raise SystemExit("WRONG: lonely pairs")
    return not_lonely


def example(n):
    """The family with 2*C(n,3)+2 members."""
    fam = []
    for t in combinations(range(n), 3):
        for minus in (None, 0, 1, 2) if t == (0, 1, 2) else (None, 2):
            v = [0] * n
            for place, i in enumerate(t):
                v[i] = -1 if place == minus else 1
            fam.append(tuple(v))
    return fam


def star(n):
    """All signed triples with a plus at position 0."""
    return [v for v in vectors(n) if v[0] == 1]


def clash_free(fam):
    return not any(clash(u, v) for u, v in combinations(fam, 2))


def must(condition, text):
    if not condition:
        raise SystemExit("WRONG: " + text)
    print("ok  ", text)


def main():
    for n in range(4, 11):
        fam = example(n)
        must(clash_free(fam) and len(fam) == len(set(fam)) == 2 * choose3(n) + 2,
             "1. n = %d: the example has %d signed triples and no product -2" % (n, len(fam)))
    for n in range(4, 8):
        fam = star(n)
        must(clash_free(fam) and len(fam) == 2 * (n - 1) * (n - 2),
             "2. n = %d: the star has %d and no product -2" % (n, len(fam)))
    for n, value in ((3, 8), (4, 12), (5, 24)):
        must(largest(vectors(n)) == value, "3. n = %d: the maximum is %d" % (n, value))

    far = [v for v in vectors(6) if sum(map(abs, v[:3])) <= 1]
    must(largest(far) == 28, "4. n = 6, triples with at most one position in {1,2,3}: maximum 28")

    constants = []
    for k in range(3, 12):
        p = k - 1
        g = p * choose(p * p - 1, p)
        for n in range(p * p, p * p + 50):
            if k * (choose(n, k) + g) != 2 * k * choose(n, k) + p * choose(k * k - 2 * k, p):
                raise SystemExit("WRONG: corollary for k = %d, n = %d" % (k, n))
            g += choose(n, p)
        constants.append(p * choose(k * k - 2 * k, p) // k)
    must(constants[:3] == [2, 42, 1092], "5. the formula of the corollary for k = 3 to 11, constants %s ..." % constants[:3])

    must(all(check_push_on_common_places(s) for s in (1, 2, 3)), "6. Lemma 7: pushed sets stay disjoint, all cases up to 3 places")
    must(check_push_and_restriction(), "6. Lemma 7: push and restriction, all sets of patterns on 3 places")

    random.seed(1)
    for n, k, D, rounds in ((5, 3, 2, 30), (6, 3, 2, 20), (6, 4, 2, 10), (6, 4, 3, 10), (6, 5, 4, 10), (7, 5, 4, 2)):
        must(all(check_whole_push(n, k, D) for _ in range(rounds)),
             "7. n = %d, k = %d, D = %d: the push works for %d random families" % (n, k, D, rounds))
    for q, k, D, rounds in ((5, 3, 2, 9), (5, 4, 2, 9), (5, 4, 3, 6), (5, 5, 3, 3), (5, 5, 4, 3)):
        seen = check_code(q, k, D, rounds)
        print("ok   8. code with q = %d, k = %d, D = %d: the count holds in %d random cases (%d pairs not lonely)"
              % (q, k, D, rounds, seen))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
