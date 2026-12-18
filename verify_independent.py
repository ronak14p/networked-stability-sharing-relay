"""Independent referee verifier (R1). Python 3 standard library only.

Written from the manuscript statements, without reusing verify_primary.py.
Exact arithmetic uses fractions.Fraction: Faddeev-LeVerrier characteristic
polynomials, Sturm sequences (root counts with multiplicity), Sylvester
criteria, exact rank, and exact matrix identities in Q(sqrt X, sqrt Y).
Floating point is used only for root finding (Durand-Kerner), symmetric
eigenvalues (Jacobi) and RK4 integration, always with explicit tolerances.
Every hypothesis of the main results is also violated in a negative control.
"""
import cmath
import math
import random
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import product

RNG = random.Random(20261217)
counts = Counter()
failures = []


def check(group, cond, info=""):
    counts[group] += 1
    if not cond:
        failures.append((group, info))


# ---------------------------------------------------------------- matrices
def zeros(n, m=None):
    return [[Fr(0)] * (n if m is None else m) for _ in range(n)]


def eye(n, c=1):
    return [[Fr(c) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def T(A):
    return [list(r) for r in zip(*A)]


def mm(A, B):
    Bt = T(B)
    return [[sum((x * y for x, y in zip(r, c)), Fr(0) * 0) for c in Bt] for r in A]


def madd(A, B, s=1):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(A, B)]


def msc(c, A):
    return [[c * x for x in r] for r in A]


def mv(A, v):
    return [sum((a * x for a, x in zip(r, v)), Fr(0)) for r in A]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), Fr(0))


def rank(A):
    A = [list(map(Fr, r)) for r in A]
    rk, rows, cols = 0, len(A), len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for i in range(rows):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def det(A):
    A = [list(map(Fr, r)) for r in A]
    n, d = len(A), Fr(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def inv(A):
    n = len(A)
    M = [list(map(Fr, r)) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        p = M[c][c]
        M[c] = [x / p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]


def posdef(A):
    """Sylvester: symmetric and all leading principal minors positive."""
    n = len(A)
    return all(A[i][j] == A[j][i] for i in range(n) for j in range(n)) and \
        all(det([r[:k] for r in A[:k]]) > 0 for k in range(1, n + 1))


def charpoly(A):
    """Faddeev-LeVerrier. Returns coefficients of det(tI-A), highest first."""
    n = len(A)
    c = [Fr(1)]
    Mk = zeros(n)
    I = eye(n)
    for k in range(1, n + 1):
        Mk = madd(mm(A, Mk), msc(c[-1], I))
        ck = -trace(mm(A, Mk)) / k
        c.append(ck)
    return c


# ------------------------------------------------------------- polynomials
def ptrim(p):
    p = list(p)
    while len(p) > 1 and p[0] == 0:
        p.pop(0)
    return p


def peval(p, x):
    r = 0 * x
    for c in p:
        r = r * x + c
    return r


def pder(p):
    n = len(p) - 1
    return ptrim([c * (n - i) for i, c in enumerate(p[:-1])]) if n > 0 else [Fr(0)]


def pmod(a, b):
    a, b = ptrim(a), ptrim(b)
    while len(a) >= len(b) and any(a):
        f = a[0] / b[0]
        a = [x - f * y for x, y in zip(a, b + [Fr(0)] * (len(a) - len(b)))][1:]
        a = ptrim(a) if a else [Fr(0)]
    return a


def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while any(b):
        a, b = b, pmod(a, b)
    return [x / a[0] for x in a]


def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def pdivmod(a, b):
    a, b = list(ptrim(a)), ptrim(b)
    qd = []
    while len(a) >= len(b):
        f = a[0] / b[0]
        qd.append(f)
        a = [x - f * y for x, y in zip(a, b + [Fr(0)] * (len(a) - len(b)))][1:]
    return (qd or [Fr(0)]), (a or [Fr(0)])


def hurwitz_poly(p):
    """Exact Hurwitz test: all leading Hurwitz minors of the monic p positive."""
    p = [x / p[0] for x in ptrim(p)]
    n = len(p) - 1
    if n == 0:
        return True
    H = [[(p[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else Fr(0)) for j in range(n)]
         for i in range(n)]
    return all(det([r[:k] for r in H[:k]]) > 0 for k in range(1, n + 1))


def sturm_distinct(p, lo, hi):
    """Number of distinct real roots of p in (lo, hi]."""
    p = ptrim(p)
    if len(p) == 1:
        return 0
    seq = [p, pder(p)]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = pmod(seq[-2], seq[-1])
        if not any(r):
            break
        seq.append([-x for x in r])

    def var(x):
        s = [v for v in (peval(q, x) for q in seq) if v != 0]
        return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))
    return var(lo) - var(hi)


def count_mult(p, lo, hi):
    """Real roots of p in [lo, hi] counted with multiplicity."""
    total, g = 0, ptrim(p)
    while len(g) > 1:
        total += sturm_distinct(g, lo, hi) + (1 if peval(g, lo) == 0 else 0)
        g = pgcd(g, pder(g))
    return total


def roots(p):
    """Durand-Kerner on the monic float polynomial."""
    p = [complex(float(c)) for c in ptrim(p)]
    p = [c / p[0] for c in p]
    n = len(p) - 1
    R = 1 + max(abs(c) for c in p[1:])
    z = [R * cmath.exp(2j * math.pi * (k + 0.4) / n) for k in range(n)]
    for _ in range(3000):
        nz = []
        for i in range(n):
            den = 1
            for j in range(n):
                if j != i:
                    den *= z[i] - z[j]
            nz.append(z[i] - peval(p, z[i]) / den)
        if max(abs(a - b) for a, b in zip(nz, z)) < 1e-15:
            z = nz
            break
        z = nz
    return z


def abscissa(A):
    return max(z.real for z in roots(charpoly(A)))


def jacobi_eigs(S):
    A = [[float(x) for x in r] for r in S]
    n = len(A)
    for _ in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26:
            break
        for p_ in range(n):
            for q in range(p_ + 1, n):
                if abs(A[p_][q]) < 1e-300:
                    continue
                th = 0.5 * math.atan2(2 * A[p_][q], A[q][q] - A[p_][p_])
                c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    akp, akq = A[k][p_], A[k][q]
                    A[k][p_], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p_][k], A[q][k]
                    A[p_][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted(A[i][i] for i in range(n))


def hurwitz3(d, q, c):
    return d > 0 and q > 0 and c > 0 and c < d * q


def rfr(lo, hi, den=12):
    return Fr(RNG.randint(lo * den, hi * den), den)


def rat_orth(n):
    """Rational orthogonal matrix by the Cayley transform of a rational skew."""
    S = zeros(n)
    for i in range(n):
        for j in range(i + 1, n):
            v = Fr(RNG.randint(-4, 4), RNG.randint(1, 3))
            S[i][j], S[j][i] = v, -v
    I = eye(n)
    return mm(madd(I, S, -1), inv(madd(I, S)))


# ============================================================ G1 component
for _ in range(60):
    n = RNG.randint(2, 6)
    S = zeros(n)
    for i in range(n):
        for j in range(i, n):
            S[i][j] = S[j][i] = rfr(-3, 3)
    Z = zeros(n)
    for i in range(n):
        for j in range(i + 1, n):
            v = rfr(-4, 4) if RNG.random() < 0.6 else Fr(0)
            Z[i][j], Z[j][i] = v, -v
    M = madd(S, Z)
    x = [rfr(-3, 3) for _ in range(n)]
    check("component: x^T Z x = 0 exactly", sum(a * b for a, b in zip(x, mv(Z, x))) == 0)
    check("component: tr M = tr S exactly", trace(M) == trace(S))
    check("component: alpha >= tr/n (numeric)", abscissa(M) >= float(trace(S)) / n - 1e-9)
    # negative control: a non-skew coupling does not cancel in the energy
    W = [r[:] for r in Z]
    W[0][1] += 1
    check("component control: non-skew transfer leaks energy",
          sum(a * b for a, b in zip(x, mv(W, x))) == x[0] * x[1] + 0 and
          (x[0] * x[1] == 0 or sum(a * b for a, b in zip(x, mv(W, x))) != 0))
    # gauge: constant payoff shift
    p, u, v, c = rfr(0, 1), rfr(-3, 3), rfr(-3, 3), rfr(-3, 3)
    check("component: gauge shift", p * (1 - p) * ((u + c) - (v + c)) == p * (1 - p) * (u - v)
          and p * (u + c) + (1 - p) * (v + c) == p * u + (1 - p) * v + c)

# ================================================================ G2 pair
for _ in range(400):
    a = rfr(0, 5) + Fr(1, 24)
    m = a + rfr(0, 5) + Fr(1, 24)
    k = rfr(-8, 8)
    M = [[-m, k], [-k, a]]
    dl = k * k - m * a
    h = (m + a) / 2
    check("pair: charpoly t^2+(m-a)t+delta", charpoly(M) == [1, m - a, dl])
    adjM = [[a, -k], [k, -m]]
    check("pair: adj(M) M = delta I", mm(adjM, M) == eye(2, dl))
    P = madd(eye(2, dl), mm(T(adjM), adjM))
    L = madd(mm(T(M), P), mm(P, M))
    check("pair: M^T P + P M = -2(m-a) delta I", L == eye(2, -2 * (m - a) * dl))
    check("pair: P > 0 and -L > 0 iff delta > 0", (posdef(P) and posdef(msc(-1, L))) == (dl > 0))
    al = (float(a) - float(m)) / 2 + math.sqrt(max(0.0, float(h * h - k * k)))
    check("pair: abscissa formula (numeric)", abs(abscissa(M) - al) < 1e-6 * (1 + abs(al)))
    if abs(al) > 1e-9:
        check("pair: stable iff delta > 0 (numeric abscissa)", (dl > 0) == (al < 0))
    if dl < 0:
        check("pair control: delta<0 gives positive real root (Sturm)",
              count_mult(charpoly(M), Fr(1, 10**9), m + a + k * k) >= 1)
    if dl == 0:
        check("pair control: delta=0 gives root 0", peval(charpoly(M), Fr(0)) == 0)
    check("pair: h^2 - ma = (m-a)^2/4", h * h - m * a == (m - a) ** 2 / 4)
# monotone decay rate up to h and plateau after it
for _ in range(100):
    a = rfr(0, 3) + Fr(1, 10)
    m = a + rfr(0, 3) + Fr(1, 10)
    h = float((m + a) / 2)
    f = lambda kk: (float(a) - float(m)) / 2 + math.sqrt(max(0.0, h * h - kk * kk))
    ks = [math.sqrt(float(m * a)) + (h - math.sqrt(float(m * a))) * i / 20 for i in range(21)]
    check("pair: decay rate strictly increasing on [sqrt(ma), h]",
          all(f(x) > f(y) for x, y in zip(ks, ks[1:])))
    check("pair: plateau (m-a)/2 beyond h",
          all(abs(f(h * (1 + j / 7)) - (float(a) - float(m)) / 2) < 1e-12 for j in range(5)))
    # at |k| = h: double root, one-dimensional eigenspace
    hf = (m + a) / 2
    M = [[-m, hf], [-hf, a]]
    cp = charpoly(M)
    check("pair: double root at |k|=h", cp[1] ** 2 == 4 * cp[2])
    lam = -(m - a) / 2
    check("pair: defective at |k|=h (rank(M-lam I)=1)", rank(madd(M, eye(2, -lam))) == 1)
# negative control: symmetric (non-skew) coupling never stabilizes
for _ in range(100):
    a, m, k = rfr(0, 3) + Fr(1, 9), rfr(0, 6) + Fr(1, 9), rfr(-9, 9)
    check("pair control: symmetric coupling has det<0, positive root",
          det([[-m, k], [k, a]]) < 0 and count_mult(charpoly([[-m, k], [k, a]]), Fr(0), 100 + k * k + m) >= 1)

# ============================================================ G3 matched
for _ in range(80):
    n = RNG.randint(1, 3)
    ms, as_, ks = [], [], []
    M = zeros(2 * n)
    for i in range(n):
        a = rfr(0, 3) + Fr(1, 5)
        m = a + rfr(0, 3) + Fr(1, 5)
        k = rfr(-6, 6)
        ms.append(m), as_.append(a), ks.append(k)
        M[i][i], M[n + i][n + i], M[i][n + i], M[n + i][i] = -m, a, k, -k
    st = abscissa(M) < -1e-9
    check("matched: stable iff every k_i^2 > m_i a_i",
          st == all(k * k > m * a for m, a, k in zip(ms, as_, ks)) or
          any(abs(float(k * k - m * a)) < 1e-6 for m, a, k in zip(ms, as_, ks)))
    B = sum(m * a for m, a in zip(ms, as_)) + rfr(0, 2) + Fr(1, 100)
    slack = (B - sum(m * a for m, a in zip(ms, as_))) / n
    check("matched: equal slack split stabilizes within budget",
          all(m * a + slack > m * a for m, a in zip(ms, as_)) and
          sum(m * a + slack for m, a in zip(ms, as_)) == B)
    # control: large total, one channel underfunded
    if n >= 2:
        kk = [Fr(100)] * n
        kk[0] = Fr(0)
        M2 = [r[:] for r in M]
        for i in range(n):
            M2[i][n + i], M2[n + i][i] = kk[i], -kk[i]
        check("matched control: one underfunded channel stays unstable", abscissa(M2) > 0)
# isotropic: arbitrary square K works iff sigma_min(K)^2 > ma iff K^T K - ma I > 0
for _ in range(150):
    dd = RNG.randint(2, 3)
    a = rfr(0, 2) + Fr(1, 4)
    m = a + rfr(0, 2) + Fr(1, 4)
    K = [[rfr(-4, 4, 4) for _ in range(dd)] for _ in range(dd)]
    M = zeros(2 * dd)
    for i in range(dd):
        M[i][i], M[dd + i][dd + i] = -m, a
        for j in range(dd):
            M[i][dd + j], M[dd + j][i] = K[i][j], -K[i][j]
    crit = posdef(madd(mm(T(K), K), eye(dd, -m * a)))
    al = abscissa(M)
    if abs(al) > 1e-6:
        check("matched: isotropic sigma_min criterion", crit == (al < 0))

# ============================================================ G4 rank thm
def rank_case(p, dd, r, lams, A=None, Q=None):
    if A is None:
        Bm = [[Fr(RNG.randint(-2, 2)) for _ in range(p)] for _ in range(p)]
        A = madd(mm(Bm, T(Bm)), eye(p, rfr(0, 2) + Fr(1, 2)))
    if Q is None:
        Q = rat_orth(dd)
    D = mm(mm(Q, [[lams[i] if i == j else Fr(0) for j in range(dd)] for i in range(dd)]), T(Q))
    while True:
        U = [[Fr(RNG.randint(-3, 3)) for _ in range(r)] for _ in range(p)]
        V = [[Fr(RNG.randint(-3, 3)) for _ in range(dd)] for _ in range(r)]
        K = mm(U, V) if r > 0 else zeros(p, dd)
        if rank(K) == r:
            break
    n = p + dd
    M = zeros(n)
    for i in range(p):
        for j in range(p):
            M[i][j] = -A[i][j]
        for j in range(dd):
            M[i][p + j] = K[i][j]
            M[p + j][i] = -K[i][j]
    for i in range(dd):
        for j in range(dd):
            M[p + i][p + j] = D[i][j]
    return A, D, K, M


for trial in range(70):
    p = RNG.randint(1, 3)
    dd = RNG.randint(2, 4)
    r = RNG.randint(0, min(p, dd - 1))
    lams = sorted({rfr(0, 6) + Fr(1, 3) for _ in range(dd)}, reverse=True)
    while len(lams) < dd:
        lams.append(lams[-1] / 2)
    lams = sorted(lams, reverse=True)
    A, D, K, M = rank_case(p, dd, r, lams)
    cp = charpoly(M)
    # Hall condition on consecutive windows <=> a valid selection exists
    ok = True
    for i in range(dd - r):
        for j in range(i, dd - r):
            need = j - i + 1
            have = count_mult(cp, lams[j + r], lams[i])
            ok &= have >= need
    check("rank: d-r roots selectable in [lam_{i+r}, lam_i] (exact Sturm/Hall)", ok,
          (p, dd, r))
    check("rank: >= d-r positive real roots (with multiplicity)",
          count_mult(cp, Fr(1, 10**12), lams[0]) >= dd - r)
    # Schur complement: det B(t) vanishes at a numerical root in the window
    for i in range(dd - r):
        rs = [z.real for z in roots(cp) if abs(z.imag) < 1e-7 and
              float(lams[i + r]) - 1e-7 <= z.real <= float(lams[i]) + 1e-7]
        check("rank: numeric root in each window", len(rs) >= 1)
        if rs:
            t = rs[0]
            Af = [[float(x) for x in row] for row in A]
            Ai = [[float(x) for x in row] for row in inv([[Fr(A[u][v]) + (Fr(t) if u == v else 0)
                                                           for v in range(p)] for u in range(p)])]
            Bt = [[float(D[u][v]) - (t if u == v else 0) -
                   sum(float(K[x][u]) * Ai[x][y] * float(K[y][v]) for x in range(p) for y in range(p))
                   for v in range(dd)] for u in range(dd)]
            ev = jacobi_eigs(Bt)
            check("rank: B(t) singular at the selected root", min(abs(e) for e in ev) < 1e-5)
            # ordered-slot sandwich: lam_{i+r}-t <= f_i(t) <= lam_i - t at sample t
        ts = [float(lams[dd - 1]) + (float(lams[0]) - float(lams[dd - 1])) * u / 6 + 0.01 for u in range(6)]
    for t in ts:
        Ai = inv([[A[u][v] + (Fr(t) if u == v else 0) for v in range(p)] for u in range(p)])
        Bt = madd(madd(D, eye(dd, -Fr(t))), mm(mm(T(K), Ai), K), -1)
        f = sorted(jacobi_eigs(Bt), reverse=True)
        for i in range(dd - r):
            check("rank: min-max sandwich lam_{i+r}-t <= f_i(t) <= lam_i-t",
                  float(lams[i + r]) - t - 1e-9 <= f[i] <= float(lams[i]) - t + 1e-9)

# geometric multiplicity with repeated receiver eigenvalues, general A and K
for trial in range(30):
    p = RNG.randint(1, 2)
    mult = RNG.randint(2, 3)
    r = RNG.randint(1, min(p, mult - 1))
    lam = rfr(1, 4) + Fr(1, 7)
    lams = [lam] * mult + [lam / 3]
    A, D, K, M = rank_case(p, mult + 1, r, lams)
    nul = (p + mult + 1) - rank(madd(M, eye(p + mult + 1, -lam)))
    check("rank: repeated eigenvalue has geometric multiplicity >= mult - r", nul >= mult - r,
          (nul, mult, r))
# sharpness: A = mI, D = aI, r singular values above sqrt(ma), others zero
for trial in range(25):
    p = RNG.randint(1, 3)
    dd = RNG.randint(p, p + 2) if p < 4 else p
    dd = max(dd, 2)
    r = RNG.randint(0, min(p, dd - 1))
    a = rfr(0, 2) + Fr(1, 3)
    m = a + rfr(0, 2) + Fr(1, 3)
    n = p + dd
    M = zeros(n)
    for i in range(p):
        M[i][i] = -m
    for i in range(dd):
        M[p + i][p + i] = a
    for i in range(r):
        g = Fr(math.isqrt(int(m * a)) + 1 + RNG.randint(0, 3))
        M[i][p + i], M[p + i][i] = g, -g
    cp = charpoly(M)
    pos = count_mult(cp, Fr(1, 10**12), a + 1)
    nonpos_ok = abs(max(z.real for z in roots(cp) if abs(z.real - float(a)) > 1e-6)
                    if dd - r < n else -1) >= 0
    check("rank: sharpness, exactly d-r positive real roots", pos == dd - r, (p, dd, r, pos))
    quo = cp
    for _ in range(dd - r):
        quo, rem = pdivmod(quo, [Fr(1), -a])
        check("rank: sharpness, (t-a) divides charpoly", not any(rem))
    check("rank: sharpness, quotient Hurwitz (exact determinants)", hurwitz_poly(quo))
    check("rank: sharpness, geometric multiplicity of a is d-r",
          n - rank(madd(M, eye(n, -a))) == dd - r)
# control: full rank (r = d) interface can remove every positive mode
for trial in range(20):
    dd = RNG.randint(2, 3)
    a = rfr(0, 2) + Fr(1, 3)
    m = a + rfr(0, 2) + Fr(1, 3)
    Q = rat_orth(dd)
    g = Fr(math.isqrt(int(m * a)) + 2)
    K = msc(g, Q)
    M = zeros(2 * dd)
    for i in range(dd):
        M[i][i], M[dd + i][dd + i] = -m, a
        for j in range(dd):
            M[i][dd + j], M[dd + j][i] = K[i][j], -K[i][j]
    check("rank control: full-rank interface removes all positive modes",
          count_mult(charpoly(M), Fr(0), 10**6) == 0 and abscissa(M) < 0)

# =============================================================== G5 star
for trial in range(300):
    a = rfr(0, 4) + Fr(1, 8)
    b = rfr(0, 4) + Fr(1, 8)
    m = rfr(0, 12) + Fr(1, 8)
    k1, k2 = rfr(-6, 6), rfr(-6, 6)
    X, Y = k1 * k1, k2 * k2
    M = [[-m, k1, k2], [-k1, a, 0], [-k2, 0, b]]
    cp = charpoly(M)
    tvar = [Fr(1), Fr(0)]
    target = ptrim([c1 + c2 + c3 for c1, c2, c3 in zip(
        pmul(pmul([1, m], [1, -a]), [1, -b]),
        [0, 0] + pmul([X], [1, -b]), [0, 0] + pmul([Y], [1, -a]))])
    check("star: charpoly (t+m)(t-a)(t-b)+X(t-b)+Y(t-a)", cp == target)
    lo, hi = min(a, b), max(a, b)
    check("star: root in [min(a,b), max(a,b)] (Sturm)", count_mult(cp, lo, hi) >= 1)
    check("star: Hurwitz fails", not hurwitz3(cp[1], cp[2], cp[3]))
    if m > a + b and cp[2] > 0:
        check("star: positive linear coeff forces negative constant", cp[3] < 0)
    if a != b and k1 != 0 and k2 != 0:
        # donor coordinate of the surviving mode is nonzero: (t-a)y1 = -k1 x etc.
        rs = [z.real for z in roots(cp) if abs(z.imag) < 1e-8 and z.real > 0]
        for t in rs:
            # eigenvector from rows 2,3 with donor coordinate x=1: y_i = -k_i/(t - lam_i)... check finite
            check("star: surviving mode has donor coordinate (t not a receiver rate)",
                  abs(t - float(a)) > 1e-9 and abs(t - float(b)) > 1e-9)
for kk in range(2, 7):
    for trial in range(12):
        rates = [rfr(0, 5) + Fr(1, 6) for _ in range(kk)]
        g = [rfr(-4, 4) for _ in range(kk)]
        m = rfr(0, 20) + Fr(1, 6)
        n = kk + 1
        M = zeros(n)
        M[0][0] = -m
        for i in range(kk):
            M[0][1 + i], M[1 + i][0], M[1 + i][1 + i] = g[i], -g[i], rates[i]
        cp = charpoly(M)
        check("star K_{1,k}: >= k-1 positive real modes (Sturm, multiplicity)",
              count_mult(cp, Fr(1, 10**12), max(rates)) >= kk - 1)
# a = b repeated receiver: eigenvalue a with geometric multiplicity >= 1
for trial in range(20):
    a = rfr(0, 3) + Fr(1, 5)
    m = rfr(0, 9) + Fr(1, 5)
    k1, k2 = rfr(-5, 5), rfr(-5, 5)
    M = [[-m, k1, k2], [-k1, a, 0], [-k2, 0, a]]
    check("star: a=b leaves eigenvalue a", 3 - rank(madd(M, eye(3, -a))) >= 1)

# ============================================================ G6 cubic RH
def cubic_alpha(d, q, c):
    return max(z.real for z in roots([1, d, q, c]))


for trial in range(1500):
    d, q, c = rfr(-3, 5, 6), rfr(-3, 5, 6), rfr(-3, 5, 6)
    al = cubic_alpha(d, q, c)
    if abs(al) > 1e-6:
        check("cubic: Hurwitz criterion vs numeric roots", hurwitz3(d, q, c) == (al < 0))
    x = rfr(-3, 3)
    y2 = 3 * x * x + 2 * d * x + q
    re = x ** 3 - 3 * x * y2 + d * (x * x - y2) + q * x + c
    check("cubic: substitution identity 8x^3+8dx^2+2(d^2+q)x+dq-c",
          -re == 8 * x ** 3 + 8 * d * x * x + 2 * (d * d + q) * x + d * q - c)
# factor form necessity
for trial in range(200):
    u, v, z = rfr(0, 4) + Fr(1, 9), rfr(0, 4) + Fr(1, 9), rfr(0, 4) + Fr(1, 9)
    cp = pmul([1, u], [1, v, z])
    check("cubic: stable factorization satisfies Hurwitz", hurwitz3(cp[1], cp[2], cp[3]))

# ========================================================= G7 relay region
def relay_M(m, a, b, k, w):
    return [[-m, k, 0], [-k, a, w], [0, -w, b]]


def chi_coeffs(m, a, b, X, Y):
    return [Fr(1), m - a - b, X + Y + a * b - m * (a + b), m * a * b + m * Y - b * X]


def F_(m, a, b, r):
    return (m - r) ** 2 * (a + b + 2 * r) / (m + b)


def G_(m, a, b, r):
    return (b + r) ** 2 * (m - a - 2 * r) / (m + b)


# charpoly identity in (k, w) by exact interpolation: degree <= 2 in X and Y
for trial in range(40):
    m, a, b = rfr(0, 9) + Fr(1, 3), rfr(0, 3) + Fr(1, 3), rfr(0, 3) + Fr(1, 3)
    ok = all(charpoly(relay_M(m, a, b, k, w)) == chi_coeffs(m, a, b, k * k, w * w)
             for k in map(Fr, range(-2, 3)) for w in map(Fr, range(-2, 3)))
    check("relay: charpoly coefficients (polynomial identity, 25 nodes)", ok)

for trial in range(400):
    a, b = rfr(0, 3) + Fr(1, 4), rfr(0, 3) + Fr(1, 4)
    dd = rfr(0, 4) + Fr(1, 4)
    m = a + b + dd
    s = dd / 3
    r = s * Fr(RNG.randint(0, 95), 100)
    mp, ap, bp = m - r, a + r, b + r
    Fr_, Gr_ = F_(m, a, b, r), G_(m, a, b, r)
    # inverse formula in shifted coordinates
    X, Y = rfr(0, 30), rfr(0, 10)
    _, d1, q1, c1 = chi_coeffs(mp, ap, bp, X, Y)
    check("relay: inverse formula X = F + (m'q-c)/(m+b)", X == Fr_ + (mp * q1 - c1) / (m + b))
    check("relay: inverse formula Y = G + (b'q+c)/(m+b)", Y == Gr_ + (bp * q1 + c1) / (m + b))
    check("relay: shifted charpoly = chi(t - r)",
          chi_coeffs(mp, ap, bp, X, Y) ==
          ptrim([sum(Fr(math.comb(j, i)) * cc * (-r) ** (j - i) for j, cc in
                     zip(range(3, -1, -1), chi_coeffs(m, a, b, X, Y)) if j >= i)
                 for i in range(3, -1, -1)]))
    # strict rate feasibility at a random installation
    Xb = Fr_ + rfr(-2, 4)
    Yb = Gr_ + rfr(-1, 2)
    claimed = 3 * r < dd and Xb > Fr_ and Yb > Gr_
    if claimed:
        e = min(Xb - Fr_, Yb - Gr_)
        q, c = e, (dd - 3 * r) * e / 2
        X = Fr_ + (mp * q - c) / (m + b)
        Y = Gr_ + (bp * q + c) / (m + b)
        _, d1, q1, c1 = chi_coeffs(mp, ap, bp, X, Y)
        check("relay: construction feasible and within caps",
              hurwitz3(d1, q1, c1) and X <= Xb and Y <= Yb and X > 0 and Y > 0)
        al = max(z.real for z in roots(chi_coeffs(m, a, b, X, Y)))
        check("relay: construction attains alpha < -r (numeric)", al < -float(r) + 1e-9)
    # adversarial search: no (X,Y) in box beats a claimed-infeasible installation
    hits = 0
    for _ in range(40):
        X = Xb * Fr(RNG.randint(0, 1000), 1000)
        Y = Yb * Fr(RNG.randint(0, 1000), 1000)
        if X < 0 or Y < 0:
            continue
        _, d1, q1, c1 = chi_coeffs(mp, ap, bp, X, Y)
        if hurwitz3(d1, q1, c1):
            hits += 1
            check("relay: every feasible design is above both walls", X > Fr_ and Y > Gr_)
    if not claimed:
        check("relay: claimed-infeasible installation has no feasible grid design", hits == 0)
    # on-wall controls
    for X, Y in [(Fr_, Gr_ + 1), (Fr_ + 1, Gr_), (Fr_, Gr_)]:
        _, d1, q1, c1 = chi_coeffs(mp, ap, bp, X, Y)
        check("relay control: a gain exactly on its wall misses rate r", not hurwitz3(d1, q1, c1))
    # control: zero relay gain
    _, d1, q1, c1 = chi_coeffs(m, a, b, Fr_ + 100, Fr(0))
    check("relay control: w = 0 is never stable", not hurwitz3(d1, q1, c1))
    # control: trace condition violated (m <= a + b)
    for mm_ in (a + b, (a + b) * Fr(9, 10)):
        _, d1, q1, c1 = chi_coeffs(mm_, a, b, rfr(0, 50), rfr(0, 50))
        check("relay control: m <= a+b never stable", not hurwitz3(d1, q1, c1))
    # derivative identities and monotonicity
    h = Fr(1, 10**6)
    # F and G are cubics in r, so the central difference is F'(r) + F'''(r) h^2/6
    check("relay: (m+b)F' = 2(m-r)(d-3r) (exact central difference)",
          (m + b) * (F_(m, a, b, r + h) - F_(m, a, b, r - h)) / (2 * h)
          == 2 * (m - r) * (dd - 3 * r) + 2 * h * h)
    check("relay: (m+b)G' = 2(b+r)(d-3r) (exact central difference)",
          (m + b) * (G_(m, a, b, r + h) - G_(m, a, b, r - h)) / (2 * h)
          == 2 * (b + r) * (dd - 3 * r) - 2 * h * h)
    t2 = r + (s - r) * Fr(RNG.randint(1, 100), 100)
    check("relay: F, G strictly increasing on [0,s]",
          t2 == r or (F_(m, a, b, r) < F_(m, a, b, t2) and G_(m, a, b, r) < G_(m, a, b, t2)))
    check("relay: F+G symmetric closed form",
          F_(m, a, b, r) + G_(m, a, b, r) == (m - r) * (a + b + 2 * r) - (a + r) * (b + r)
          and F_(m, a, b, r) + G_(m, a, b, r) == F_(m, b, a, r) + G_(m, b, a, r))
    # boundary optimum: gains on both walls give a double pole at -r
    cp = chi_coeffs(m, a, b, Fr_, Gr_)
    check("relay: wall gains give (t+r)^2 (t+r+d-3r)",
          cp == ptrim(pmul(pmul([1, r], [1, r]), [1, r + dd - 3 * r])))

# best-rate: random installations, no sampled design beats r_*
for trial in range(40):
    a, b = rfr(0, 2) + Fr(1, 4), rfr(0, 2) + Fr(1, 4)
    dd = rfr(0, 3) + Fr(1, 4)
    m = a + b + dd
    s = dd / 3
    rs = s * Fr(RNG.randint(5, 95), 100)
    Xb, Yb = F_(m, a, b, rs), G_(m, a, b, rs) + rfr(0, 2)
    best = -1e9
    for _ in range(150):
        X, Y = Xb * Fr(RNG.randint(0, 1000), 1000), Yb * Fr(RNG.randint(0, 1000), 1000)
        best = max(best, -max(z.real for z in roots(chi_coeffs(m, a, b, X, Y))))
    check("relay: no sampled design beats r_* (numeric)", best <= float(rs) + 1e-6, (best, rs))
    al = max(z.real for z in roots(chi_coeffs(m, a, b, Xb, G_(m, a, b, rs))))
    check("relay: r_* attained at the walls", abs(al + float(rs)) < 1e-4)

# worked examples
check("example: (5,1,1) gains (9,1) -> t^3+3t^2+t+1 stable",
      chi_coeffs(Fr(5), Fr(1), Fr(1), Fr(9), Fr(1)) == [1, 3, 1, 1] and hurwitz3(3, 1, 1))
check("example: (5,1,1) gains (8,1) unstable", not hurwitz3(*chi_coeffs(Fr(5), Fr(1), Fr(1), Fr(8), Fr(1))[1:]))
check("example: (5,1,1) walls (25/3, 2/3)", (F_(5, 1, 1, Fr(0)), G_(5, 1, 1, Fr(0))) == (Fr(25, 3), Fr(2, 3)))
check("example: (6,1,2) walls (27/2,5/2), swapped (108/7,4/7)",
      (F_(6, 1, 2, Fr(0)), G_(6, 1, 2, Fr(0))) == (Fr(27, 2), Fr(5, 2)) and
      (F_(6, 2, 1, Fr(0)), G_(6, 2, 1, Fr(0))) == (Fr(108, 7), Fr(4, 7)))


def feasible0(m, a, b, Xb, Yb):
    return m > a + b and Xb > F_(m, a, b, Fr(0)) and Yb > G_(m, a, b, Fr(0))


check("example: limits (14,3) only first orientation",
      feasible0(6, 1, 2, 14, 3) and not feasible0(6, 2, 1, 14, 3))
check("example: limits (16,1) only second orientation",
      feasible0(6, 2, 1, 16, 1) and not feasible0(6, 1, 2, 16, 1))
check("example: (5,1,1) trace optimum (32/3, 4/3)",
      (Fr(4) ** 3 / 6, Fr(2) ** 3 / 6) == (Fr(32, 3), Fr(4, 3)))
check("example: no direct allocation for (5,1,1)",
      all(not hurwitz3(*charpoly([[-5, k1, k2], [-k1, 1, 0], [-k2, 0, 1]])[1:])
          for k1 in map(Fr, range(-6, 7)) for k2 in map(Fr, range(-6, 7))))


# ============================================ G8 trace optimum, Q(sqX,sqY)
class E:
    """a + b*k + c*w + d*k*w with k^2 = X, w^2 = Y (X, Y rational > 0)."""
    __slots__ = ("v", "X", "Y")

    def __init__(self, v, X, Y):
        self.v, self.X, self.Y = tuple(map(Fr, v)), X, Y

    def __add__(s, o):
        o = s._c(o)
        return E([x + y for x, y in zip(s.v, o.v)], s.X, s.Y)

    __radd__ = __add__

    def __neg__(s):
        return E([-x for x in s.v], s.X, s.Y)

    def __sub__(s, o):
        return s + (-s._c(o))

    def __rsub__(s, o):
        return s._c(o) - s

    def __mul__(s, o):
        o = s._c(o)
        a1, b1, c1, d1 = s.v
        a2, b2, c2, d2 = o.v
        X, Y = s.X, s.Y
        return E([a1 * a2 + X * b1 * b2 + Y * c1 * c2 + X * Y * d1 * d2,
                  a1 * b2 + b1 * a2 + Y * (c1 * d2 + d1 * c2),
                  a1 * c2 + c1 * a2 + X * (b1 * d2 + d1 * b2),
                  a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2], X, Y)

    __rmul__ = __mul__

    def _c(s, o):
        return o if isinstance(o, E) else E([o, 0, 0, 0], s.X, s.Y)

    def __eq__(s, o):
        return s.v == s._c(o).v

    def __float__(s):
        k, w = math.sqrt(s.X), math.sqrt(s.Y)
        a, b, c, d = map(float, s.v)
        return a + b * k + c * w + d * k * w


def emm(A, B):
    n = len(A)
    return [[sum((A[i][l] * B[l][j] for l in range(n)), E([0] * 4, A[0][0].X, A[0][0].Y))
             for j in range(n)] for i in range(n)]


def eadd(A, B, s=1):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(A, B)]


def esc(c, A):
    return [[x * c for x in r] for r in A]


for trial in range(120):
    a, b = rfr(0, 4) + Fr(1, 6), rfr(0, 4) + Fr(1, 6)
    dd = rfr(0, 6) + Fr(1, 6)
    m = a + b + dd
    s = dd / 3
    A_, C_ = m - s, b + s
    check("relay*: A - C = a + s", A_ - C_ == a + s)
    Xs, Ys = A_ ** 3 / (A_ + C_), C_ ** 3 / (A_ + C_)
    check("relay*: X*=F(s), Y*=G(s)", Xs == F_(m, a, b, s) and Ys == G_(m, a, b, s))
    check("relay*: charpoly (t+s)^3", chi_coeffs(m, a, b, Xs, Ys) == [1, 3 * s, 3 * s * s, s ** 3])
    check("relay*: Hurwitz margin dq - c = 8 s^3", 3 * s * 3 * s * s - s ** 3 == 8 * s ** 3)
    e = lambda c0=0, ck=0, cw=0, ckw=0: E([c0, ck, cw, ckw], Xs, Ys)
    k, w = e(ck=1), e(cw=1)
    Me = [[e(-m), k, e()], [-k, e(a), w], [e(), -w, e(b)]]
    I3 = [[e(1) if i == j else e() for j in range(3)] for i in range(3)]
    Z3 = [[e() for _ in range(3)] for _ in range(3)]
    N = eadd(Me, esc(s, I3))
    N2 = emm(N, N)
    N3 = emm(N2, N)
    check("relay*: N^3 = 0 exactly in Q(sqrt X*, sqrt Y*)", N3 == Z3)
    check("relay*: (N^2)_13 = k w != 0", N2[0][2] == e(ckw=1))
    TN = [list(r) for r in zip(*N)]
    TN2 = [list(r) for r in zip(*N2)]
    P = eadd(eadd(esc(s ** 4, I3), esc(s * s, emm(TN, N))), emm(TN2, N2))
    TM = [list(r) for r in zip(*Me)]
    Q = esc(-1, eadd(emm(TM, P), emm(P, Me)))
    sIN = eadd(esc(s, I3), N, -1)
    sNN2 = eadd(esc(s, N), N2, -1)
    rhs = eadd(eadd(esc(s ** 5, I3), esc(s, emm(TN2, N2))),
               eadd(esc(s ** 3, emm([list(r) for r in zip(*sIN)], sIN)),
                    esc(s, emm([list(r) for r in zip(*sNN2)], sNN2))))
    check("relay*: Q = s^5 I + s N2'N2 + s^3 |sI-N|^2 + s |sN-N2|^2 (exact)", Q == rhs)
    Pf = [[float(x) for x in r] for r in P]
    Qf = [[float(x) for x in r] for r in Q]
    check("relay*: lambda_min(P) >= s^4", jacobi_eigs(Pf)[0] >= float(s) ** 4 * (1 - 1e-9))
    check("relay*: lambda_min(Q) >= s^5", jacobi_eigs(Qf)[0] >= float(s) ** 5 * (1 - 1e-9))
    # defective: e^{(M+sI)t} = I + tN + t^2 N^2/2 grows like t^2
    Nf = [[float(x) for x in r] for r in N]
    N2f = [[float(x) for x in r] for r in N2]
    gr = [math.sqrt(sum((((1 if i == j else 0) + tt * Nf[i][j] + tt * tt * N2f[i][j] / 2) ** 2)
                        for i in range(3) for j in range(3))) for tt in (10.0, 100.0)]
    check("relay*: transient factor grows (no fixed prefactor at rate s)", gr[1] > 50 * gr[0])
    # minimality: undercutting either gain loses rate s
    for X, Y in [(Xs * Fr(99, 100), Ys + 50), (Xs + 50, Ys * Fr(99, 100))]:
        al = max(z.real for z in roots(chi_coeffs(m, a, b, X, Y)))
        check("relay* control: undercutting a gain gives alpha > -s", al > -float(s) + 1e-9)
    # a non-minimal design on the trace limit: q' = omega^2 > 0, c' = 0
    om = rfr(0, 3) + Fr(1, 3)
    X2, Y2 = Xs + A_ * om / (m + b), Ys + C_ * om / (m + b)
    cp = chi_coeffs(m - s, a + s, b + s, X2, Y2)
    check("relay*: trace-limit family has q'=omega, c'=0 and X>=X*,Y>=Y*",
          cp == [1, 0, om, 0] and X2 >= Xs and Y2 >= Ys)

# ================================================================ G9 cover
for trial in range(30):
    a, m, k = Fr(1), Fr(3), Fr(2)
    a2, b2 = rfr(0, 2) + Fr(1, 4), rfr(0, 2) + Fr(1, 4)
    m2 = a2 + b2 + rfr(0, 3) + Fr(1, 4)
    e_ = Fr(1, 2)
    X = F_(m2, a2, b2, Fr(0)) + e_ * (m2 - (m2 - a2 - b2) / 2) / (m2 + b2)
    Y = G_(m2, a2, b2, Fr(0)) + e_ * (b2 + (m2 - a2 - b2) / 2) / (m2 + b2)
    check("cover: triple coefficients Hurwitz", hurwitz3(*chi_coeffs(m2, a2, b2, X, Y)[1:]))
    sing = -(rfr(0, 3) + Fr(1, 5))
    cp = pmul(pmul(charpoly([[-m, k], [-k, a]]), chi_coeffs(m2, a2, b2, X, Y)), [1, -sing])
    al = max(z.real for z in roots(cp))
    check("cover: direct sum stable", al < 0)
    # adding a forbidden cross edge is outside the theorem; just record turning it off
    check("cover: spectrum of direct sum is union (degree)", len(cp) == 7)

# ============================================================ G10 replicator
for trial in range(300):
    p = Fr(RNG.randint(1, 99), 100)
    Sii = rfr(-3, 3)
    q = Fr(RNG.randint(0, 100), 100)  # opponent frequency, own-game
    x = 2 * p - 1
    xo = 2 * q - 1
    pay = [[Sii, -Sii], [-Sii, Sii]]
    f1 = pay[0][0] * q + pay[0][1] * (1 - q)
    f2 = pay[1][0] * q + pay[1][1] * (1 - q)
    check("replicator: payoffs are (S x, -S x)", f1 == Sii * xo and f2 == -Sii * xo)
    f = rfr(-4, 4)
    mean = p * f + (1 - p) * (-f)
    pdot = p * (f - mean)
    check("replicator: pdot = 2p(1-p)f and xdot = (1-x^2) f",
          pdot == 2 * p * (1 - p) * f and 2 * pdot == (1 - x * x) * f)
    check("replicator: mean payoff = x f", mean == x * f)
for trial in range(100):
    n = RNG.randint(2, 5)
    S = [rfr(-3, 3) for _ in range(n)]
    Z = zeros(n)
    for i in range(n):
        for j in range(i + 1, n):
            v = rfr(-3, 3)
            Z[i][j], Z[j][i] = v, -v
    x = [rfr(-1, 1) for _ in range(n)]
    f = [S[i] * x[i] + sum(Z[i][j] * x[j] for j in range(n)) for i in range(n)]
    check("replicator: aggregate x.f = x.Sx pointwise",
          sum(a * b for a, b in zip(x, f)) == sum(S[i] * x[i] ** 2 for i in range(n)))
    Zs = [r[:] for r in Z]
    Zs[1][0] = -Zs[1][0]
    fs = [S[i] * x[i] + sum(Zs[i][j] * x[j] for j in range(n)) for i in range(n)]
    check("replicator control: wrong-sign transfer breaks balance",
          Z[0][1] * x[0] * x[1] == 0 or
          sum(a * b for a, b in zip(x, fs)) != sum(S[i] * x[i] ** 2 for i in range(n)))


def Vdot(x, y):
    u, v = (1 - x * x) * (-3 * x + 2 * y), (1 - y * y) * (-2 * x + y)
    return (12 * x - 16 * y) * u + (28 * y - 16 * x) * v


def V(x, y):
    return 6 * x * x - 16 * x * y + 14 * y * y


# exact quartic expansion and SOS identity as polynomial identities (grid >= degree+1)
for i, j in product(range(-3, 4), repeat=2):
    x, y = Fr(i, 3), Fr(j, 5)
    R = x * x + y * y
    check("game: Vdot = -4R + 36x^4 - 72x^3y + 72xy^3 - 28y^4",
          Vdot(x, y) == -4 * R + 36 * x ** 4 - 72 * x ** 3 * y + 72 * x * y ** 3 - 28 * y ** 4)
    check("game: 72R^2 - quartic is the stated SOS",
          72 * R * R - (36 * x ** 4 - 72 * x ** 3 * y + 72 * x * y ** 3 - 28 * y ** 4) ==
          36 * (x * x + x * y) ** 2 + 36 * (y * y - x * y) ** 2 + 72 * x * x * y * y + 64 * y ** 4)
    check("game: V = pair certificate (delta=1)", V(x, y) == R + (x - 2 * y) ** 2 + (2 * x - 3 * y) ** 2)
# dense rational disc grid, exact inequality
for i, j in product(range(-30, 31), repeat=2):
    x, y = Fr(i, 180), Fr(j, 180)
    R = x * x + y * y
    if 0 < R <= Fr(1, 36):
        check("game: Vdot <= -2R on R <= 1/36 (exact)", Vdot(x, y) <= -2 * R)
        check("game: R <= V <= 20R", R <= V(x, y) <= 20 * R)
check("game: lambda_max(P) <= 20", jacobi_eigs([[6, -8], [-8, 14]])[1] <= 20)


# RK4 along the replicator flow: V(t) <= V(0) e^{-t/10} inside V <= 1/36
def rhs(z):
    x, y = z
    return ((1 - x * x) * (-3 * x + 2 * y), (1 - y * y) * (-2 * x + y))


for trial in range(40):
    th = RNG.random() * 2 * math.pi
    rad = math.sqrt(RNG.random() / 36.0)
    z = (rad * math.cos(th) / 2.5, rad * math.sin(th) / 2.5)
    while V(*z) > 1 / 36:
        z = (z[0] / 2, z[1] / 2)
    V0, h, ok = V(*z), 0.01, True
    for step in range(1, 1001):
        k1 = rhs(z)
        k2 = rhs((z[0] + h / 2 * k1[0], z[1] + h / 2 * k1[1]))
        k3 = rhs((z[0] + h / 2 * k2[0], z[1] + h / 2 * k2[1]))
        k4 = rhs((z[0] + h * k3[0], z[1] + h * k3[1]))
        z = (z[0] + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]),
             z[1] + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]))
        ok &= V(*z) <= V0 * math.exp(-step * h / 10) * (1 + 1e-9) + 1e-15
        ok &= abs(z[0]) < 1 and abs(z[1]) < 1
    check("game: RK4 trajectory obeys V(t) <= V(0)e^{-t/10}", ok)
# general local bound (Prop. 9) for random stable pairs and trace-optimal relays
for trial in range(60):
    a = rfr(0, 2) + Fr(1, 4)
    m = a + rfr(0, 2) + Fr(1, 4)
    k = Fr(math.isqrt(int(m * a)) + 1 + RNG.randint(0, 2))
    M = [[-m, k], [-k, a]]
    adjM = [[a, -k], [k, -m]]
    dl = k * k - m * a
    P = madd(eye(2, dl), mm(T(adjM), adjM))
    Q = msc(-1, madd(mm(T(M), P), mm(P, M)))
    lq = jacobi_eigs(Q)[0]
    nP = jacobi_eigs(P)[-1]
    nM = math.sqrt(jacobi_eigs(mm(T(M), M))[-1])
    for _ in range(20):
        x = [RNG.uniform(-0.9, 0.9) for _ in range(2)]
        fx = [sum(float(M[i][j]) * x[j] for j in range(2)) for i in range(2)]
        xd = [(1 - x[i] ** 2) * fx[i] for i in range(2)]
        vd = 2 * sum(x[i] * float(P[i][j]) * xd[j] for i in range(2) for j in range(2))
        nx = x[0] ** 2 + x[1] ** 2
        check("game: general bound Vdot <= -lmin(Q)|x|^2 + 2|P||M||x|^4",
              vd <= -lq * nx + 2 * nP * nM * nx * nx + 1e-9)
    # control: wrong-sign transfer (symmetric coupling) is not stabilized locally
    check("game control: symmetric coupling linearization unstable",
          abscissa([[-m, k], [k, a]]) > 0)

# ------------------------------------------------------------------ report
for g, c in counts.items():
    bad = sum(1 for f in failures if f[0] == g)
    print(f"{'PASS' if bad == 0 else 'FAIL'} {c - bad}/{c} {g}")
tot = sum(counts.values())
print(f"TOTAL {tot - len(failures)}/{tot} checks passed in {len(counts)} groups")
if failures:
    for g, info in failures[:30]:
        print("FAILED:", g, info)
    sys.exit(1)
print("ALL PASS")
