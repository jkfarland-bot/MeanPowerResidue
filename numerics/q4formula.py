# Exact check of the conjectured closed formula for G4 (mean fourth-power residue), all n.
#   D(n) = (n - s4(n))/2 - T4(n)/n,  T4(n) = sum_{k<n} (k^4 mod n),  s4(n) = #{k mod n : n | k^4},
#   G4 = Moebius inverse of D.
# Claim: G4(n) = - sum_psi B_{1,psi} prod_{p | n} w_p(psi), over odd primitive psi with psi^4 = 1 and
# conductor f | n, where for p^k || n:
#   p | f, c = v_p(f):  w = p^{3j} if k = 4j + c (j >= 0), else 0;
#   p not | f, z = psi(p), k = 4j + r with r in {1,2,3,4}:  w = 0 if r = 1, else (p z - 1) p^{3j + r - 2} z^{r - 1}.
# Arithmetic is exact: values in Z[i] as exponents of i, Bernoulli numbers as Gaussian rationals.
import sys
from fractions import Fraction as Fr
from math import gcd
from sympy import factorint, primitive_root, divisors, mobius

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500

def T4(n): return sum(pow(k, 4, n) for k in range(n))
def s4(n): return sum(1 for k in range(n) if pow(k, 4, n) == 0)
D = {n: Fr(n - s4(n), 2) - Fr(T4(n), n) for n in range(1, N + 1)}
G = {n: sum(mobius(n // d) * D[d] for d in divisors(n)) for n in range(1, N + 1)}

IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]          # i^e as (re, im)

_ind = {}
def index_table(p):
    if p not in _ind:
        g = primitive_root(p); t = {}; x = 1
        for a in range(p - 1): t[x] = a; x = x * g % p
        _ind[p] = t
    return _ind[p]

def local_chars(p, c):
    """Primitive characters of conductor p^c with values in mu_4, as functions b -> exponent of i."""
    if p == 2:
        if c == 2: return [lambda b: 0 if b % 4 == 1 else 2]
        if c == 3: return [lambda b: 0 if b % 8 in (1, 7) else 2,
                           lambda b: 0 if b % 8 in (1, 3) else 2]
        if c == 4:
            def st(b):
                b %= 16; s = 0
                if b % 4 == 3: b = (-b) % 16; s = 1
                t = {1: 0, 5: 1, 9: 2, 13: 3}[b]
                return s, t
            out = []
            for eps in (0, 1):
                for eta in (1, 3):
                    out.append(lambda b, eps=eps, eta=eta: (2 * eps * st(b)[0] + eta * st(b)[1]) % 4)
            return out
        return []
    assert c == 1
    ind = index_table(p)
    es = (1, 2, 3) if p % 4 == 1 else (2,)
    return [lambda b, e=e: (e * ind[b % p]) % 4 for e in es]

def chars_of_conductor(f):
    fac = factorint(f)
    if any((p > 2 and e != 1) or (p == 2 and e not in (2, 3, 4)) for p, e in fac.items()): return []
    res = [[]]
    for p, e in fac.items():
        res = [r + [(p, ch)] for r in res for ch in local_chars(p, e)]
    out = []
    for comps in res:
        out.append(lambda b, comps=comps: sum(ch(b) for _, ch in comps) % 4)
    return out

def B1(psi, f):
    re = im = 0
    for a in range(1, f):
        if gcd(a, f) == 1:
            x, y = IPOW[psi(a)]; re += a * x; im += a * y
    return Fr(re, f), Fr(im, f)

def gmul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

def weight(n, f, psi):
    w = (1, 0)
    for p, k in factorint(n).items():
        if f % p == 0:
            c = factorint(f)[p]
            if (k - c) % 4 or k < c: return (0, 0)
            w = (w[0] * p ** (3 * ((k - c) // 4)), w[1] * p ** (3 * ((k - c) // 4)))
        else:
            r = (k - 1) % 4 + 1; j = (k - r) // 4
            if r == 1: return (0, 0)
            z = psi(p)                                     # exponent of i
            zr = IPOW[(z * (r - 1)) % 4]
            pz1 = (p * IPOW[z][0] - 1, p * IPOW[z][1])
            sc = p ** (3 * j + r - 2)
            loc = gmul(pz1, zr); loc = (loc[0] * sc, loc[1] * sc)
            w = gmul(w, loc)
    return w

Bcache = {}
bad = 0
for n in range(1, N + 1):
    tot = (Fr(0), Fr(0))
    for f in divisors(n):
        for idx, psi in enumerate(chars_of_conductor(f)):
            if psi(f - 1) != 2: continue                  # odd: psi(-1) = -1
            key = (f, idx)
            if key not in Bcache: Bcache[key] = B1(psi, f)
            w = weight(n, f, psi)
            if w == (0, 0): continue
            t = gmul(Bcache[key], w)
            tot = (tot[0] - t[0], tot[1] - t[1])
    if tot != (G[n], 0):
        bad += 1
        if bad <= 20: print("MISMATCH n=%d %s G4=%s pred=%s" % (n, factorint(n), G[n], tot))
print("checked n = 1..%d, mismatches: %d" % (N, bad))
