# General exponent e >= 3: test of the closed formula for G_e (Moebius inverse of D_e), numerically
# (characters valued in mu_L; Bernoulli numbers in floating point, tolerance 1e-7; G_e exact).
#   D_e(n) = (n - s_e(n))/2 - T_e(n)/n,  T_e(n) = sum_{k<n} (k^e mod n),  s_e(n) = #{k mod n : n | k^e}.
# Claim: G_e(n) = - sum_psi B_{1,psi} prod_{p|n} w_p, psi odd primitive, psi^e = 1, conductor f | n;
#   p | f, c = v_p(f): w = p^{(e-1)j} if k = ej + c, else 0;
#   p not | f, z = psi(p), k = ej + r, 1 <= r <= e: w = 0 if r = 1, else (p z - 1) p^{(e-1)j + r - 2} z^{r-1}.
import sys, cmath
from fractions import Fraction as Fr
from math import gcd
from sympy import factorint, primitive_root, divisors, mobius, totient

e = int(sys.argv[1]); N = int(sys.argv[2])
D = {n: Fr(n - sum(1 for k in range(n) if pow(k, e, n) == 0), 2) - Fr(sum(pow(k, e, n) for k in range(n)), n)
     for n in range(1, N + 1)}
G = {n: sum(mobius(n // d) * D[d] for d in divisors(n)) for n in range(1, N + 1)}

def local_chars(p, c):
    """Primitive characters mod p^c with chi^e = 1, as functions b -> angle in Q/Z."""
    q = p ** c
    if p > 2:
        g = primitive_root(q); m = int(totient(q)); ind = {}; x = 1
        for a in range(m): ind[x] = a; x = x * g % q
        out = []
        for t in range(m):
            if (t * e) % m: continue
            # primitive iff not trivial on the kernel of reduction mod p^{c-1}
            if c >= 2:
                ker = [b for b in range(1, q, p ** (c - 1)) if gcd(b, p) == 1]
                if all((t * ind[b]) % m == 0 for b in ker): continue
            elif t == 0: continue
            out.append(lambda b, t=t, m=m, ind=ind, q=q: Fr(t * ind[b % q], m) % 1)
        return out
    if c == 1: return []
    # (Z/2^c)^x = <-1> x <5>, 5 of order 2^{c-2}
    m5 = 2 ** (c - 2) if c >= 2 else 1; ind5 = {}; x = 1
    for a in range(m5): ind5[x] = a; x = x * 5 % q
    def st(b):
        b %= q
        if b in ind5: return 0, ind5[b]
        return 1, ind5[(-b) % q]
    out = []
    for s in (0, 1):
        for t in range(m5):
            if (t * e) % m5 or (s * e) % 2: continue
            # primitive mod 2^c
            ok = False
            for b in range(1, q, 2 ** (c - 1) if c >= 2 else 1):
                if b % 2 == 0: continue
                a1, a2 = st(b)
                if (Fr(s * a1, 2) + Fr(t * a2, m5)) % 1 != 0: ok = True
            if c == 2: ok = (s == 1)
            if not ok: continue
            out.append(lambda b, s=s, t=t, m5=m5: (Fr(s * st(b)[0], 2) + Fr(t * st(b)[1], m5)) % 1)
    return out

_lc = {}
def chars_of_conductor(f):
    res = [[]]
    for p, c in factorint(f).items():
        if (p, c) not in _lc: _lc[(p, c)] = local_chars(p, c)
        res = [r + [ch] for r in res for ch in _lc[(p, c)]]
    return [lambda b, comps=comps: sum((ch(b) for ch in comps), Fr(0)) % 1 for comps in res]

ex = lambda a: cmath.exp(2j * cmath.pi * float(a))
bad = 0
for n in range(1, N + 1):
    tot = 0
    fac = factorint(n)
    for f in divisors(n):
        ff = factorint(f)
        for psi in chars_of_conductor(f):
            if f > 1 and psi(f - 1) != Fr(1, 2): continue
            if f == 1: continue
            w = 1
            for p, k in fac.items():
                if p in ff:
                    c = ff[p]
                    if k < c or (k - c) % e: w = 0; break
                    w *= p ** ((e - 1) * ((k - c) // e))
                else:
                    r = (k - 1) % e + 1; j = (k - r) // e
                    if r == 1: w = 0; break
                    z = ex(psi(p))
                    w *= (p * z - 1) * p ** ((e - 1) * j + r - 2) * z ** (r - 1)
            if w == 0: continue
            B = sum(a * ex(psi(a)) for a in range(1, f) if gcd(a, f) == 1) / f
            tot -= B * w
    if abs(tot - float(G[n])) > 1e-7:
        bad += 1
        if bad <= 10: print("e=%d n=%d %s G=%s pred=%s" % (e, n, fac, G[n], tot))
print("e=%d: n = 1..%d, mismatches %d, nonzero G_e at %d values" % (e, N, bad, sum(1 for v in G.values() if v)))
