"""Deterministic rational checks. Run with Python 3, no external packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

counts = Counter()


def check(group, condition):
    if not condition:
        raise AssertionError(group)
    counts[group] += 1


def tr(A):
    return list(zip(*A))


def mul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in tr(B)] for row in A]


def add(A, B):
    return [[x+y for x, y in zip(r, s)] for r, s in zip(A, B)]


def scale(c, A):
    return [[c*x for x in row] for row in A]


def det(A):
    if not A:
        return 1
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j, x in enumerate(A[0]))


def pd(A):
    return A == [list(row) for row in tr(A)] and all(
        det([row[:i] for row in A[:i]]) > 0 for i in range(1, len(A)+1))


def loss(A, P):
    return scale(-1, add(mul(tr(A), P), mul(P, A)))


def rh(m, a, b, x, y):
    p = m-a-b
    q = x+y+a*b-m*(a+b)
    r = m*a*b+m*y-b*x
    return min(p, q, r, p*q-r) > 0


grid = list(map(F, ['1/7', '1/2', '1', '5/2', '9']))
for a, d, k in product(grid, grid, range(-12, 13)):
    m = a+d
    z = k*k-m*a
    A = [[-m, k], [-k, a]]
    P = [[z+a*a+k*k, -k*(m+a)], [-k*(m+a), z+m*m+k*k]]
    check('pair identity', loss(A, P) == [[2*d*z, 0], [0, 2*d*z]])
    check('pair strictness', (pd(P) and pd(loss(A, P))) == (z > 0))
    check('critical gain', ((m+a)/2)**2-m*a == d*d/4)

for m, a, k in [(4, 1, 2), (9, 4, -6), (1, 1, 9)]:
    check('pair boundary control', det([[-m, k], [-k, a]]) == 0 or m == a)

for a, b, d in product(grid, repeat=3):
    m = a+b+d
    s = d/3
    A, C = m-s, b+s
    x, y = A**3/(A+C), C**3/(A+C)
    # In coordinates (v1, k*v2, k*w*v3), the metric changes with the gains.
    N = [[-A, 1, 0], [-x, A-C, 1], [0, -y, C]]
    G = [[1, 0, 0], [0, 1/x, 0], [0, 0, 1/(x*y)]]
    N2 = mul(N, N)
    check('nilpotence index', mul(N2, N) == [[0]*3]*3 and N2[0][2] == 1)
    M = [[v-(s if i == j else 0) for j, v in enumerate(row)]
         for i, row in enumerate(N)]
    P = add(scale(s**4, G), add(scale(s*s, mul(tr(N), mul(G, N))),
                                 mul(tr(N2), mul(G, N2))))
    check('relay Gram', pd(P) and pd(loss(M, P)) and rh(m, a, b, x, y))
    for r in (0, s/2, s*F(99, 100)):
        u, v, w = m-r, a+r, b+r
        X, Y = u*u*(v+w)/(u+w), w*w*(u-v)/(u+w)
        e = F(1, 100000)
        t = (u-v-w)/2
        U, V = X+(u-t)*e/(u+w), Y+(w+t)*e/(u+w)
        check('strict capacity', rh(u, v, w, U, V) and X < U < X+e and Y < V < Y+e)
        check('wall controls', not any([rh(u, v, w, X, V), rh(u, v, w, U, Y),
                                        rh(u, v, w, X, Y), rh(u, v, w, U, 0)]))
    for X, Y in product([0, x, y, 10000], repeat=2):
        check('star obstruction', min(X+Y+a*b-m*(a+b), m*a*b-b*X-a*Y) <= 0)
    check('trace controls', not rh(a+b, a, b, x, y) and not rh(a, a, b, x, y))

for n in range(2, 10):
    poles = list(range(1, n+1))
    vals = [(i+2)**2*prod(t-u for u in poles if u != t) for i, t in enumerate(poles)]
    for u, v in zip(vals, vals[1:]):
        check('star interlacing', u*v < 0)

for i, j in product(range(-12, 13), repeat=2):
    x, y = F(i, 72), F(j, 72)
    r = x*x+y*y
    if 0 < r <= F(1, 36):
        u, v = (1-x*x)*(-3*x+2*y), (1-y*y)*(-2*x+y)
        check('replicator dissipation', 2*((6*x-8*y)*u+(14*y-8*x)*v) <= -2*r)
        check('transfer welfare', sum((1+sign*z)/2*sign*f
              for z, f in [(x, 2*y), (y, -2*x)] for sign in [-1, 1]) == 0)
        check('wrong sign control', x*2*y+y*2*x != 0 or x*y == 0)
# A rank-two interface with distinct poles and no zero column. Rotate
# two identical donors by a rational orthogonal matrix, coupling both
# donors to all four receivers. The two surviving modes are explicit.
for j in range(4, 14):
    t = F(j)
    m = t*t-1-t
    # For each root r use k=(1,g), rates r+-1 and g^2=m+r+1.
    roots = [t, t+2*j+1]
    rates = [r+z for r in roots for z in (-1, 1)]
    U = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    K = mul(U, [[1, j, 0, 0], [0, 0, 1, j+1]])
    check('rank control', det([row[::2] for row in K]) != 0 and
          len(set(rates)) == 4 and all(all(row) for row in K))
    for i, r in enumerate(roots):
        x = [[row[i]] for row in U]
        v = [[w[0]/(a-r)] for a, w in zip(rates, mul(tr(K), x))]
        check('positive network modes', r > 0 and rates[i+2] >= r >= rates[i] and
              mul(K, v) == scale(m+r, x) and
              mul(tr(K), x) == [[(a-r)*w[0]] for a, w in zip(rates, v)])
for group, count in counts.items():
    print(f'PASS {group} {count}')
print(f'PASS total {sum(counts.values())} in {len(counts)} groups')
