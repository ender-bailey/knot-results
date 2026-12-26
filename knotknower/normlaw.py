"""The step law for Alexander polynomials, as a filter for infinite families (docs/step-law.md).

    python -m knotknower.normlaw --known
    python -m knotknower.normlaw 5_2 6_1 --cost 2 9 --workers 4

A free spot with n twists, n of one parity. The Alexander polynomial, normalised to be symmetric with value 1 at t = 1, is A k + B for n = 2k or
2k + 1. If a crossing change outside the spot takes (A, B) to (A', B'), then A B' - A' B = +-(t - 2 + 1/t) g(t) g(1/t) for a Laurent
polynomial g with whole coefficients. The sign is that of the crossing times one sign for the family.
"""
import argparse
import json
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from multiprocessing import Pool
from pathlib import Path

import snappy
from cypari import pari

from . import steplaw
from .steplaw import HALF, KNOWN

pari.allocatemem(10**8, 10**9)
SQUARE = pari("t - 2 + 1/t")


def alexander(link):
    """Symmetric, with value 1 at t = 1."""
    V = link.seifert_matrix()
    n = len(V)
    if n == 0:
        return pari("1")
    text = "[" + ";".join(",".join(str(int(x)) for x in row) for row in V) + "]"
    # S = V - V^T has determinant 1, and V - t V^T = (1 - t) V + t S.
    p = pari(f"my(V={text}, W=(V-V~)^-1*V, q=charpoly(-W, 'x)); subst(q, 'x, 't/(1-'t)) * (1-'t)^{n} / 't^{n // 2}")
    return p * pari.subst(p, "t", 1)


def value(outer, sign, n):
    f = Fraction(sign * n)
    for c in reversed(outer):
        f = c + 1 / f
    return f


def middle_lines(s, r, outer, sign):
    """[(A, B) for even n, (A, B) for odd n] of the middle knot M(s, r, x(n))."""
    from .clasp import middle
    out = []
    for parity in (0, 1):
        first, second = (alexander(middle(s, r, value(outer, sign, parity + 2 * k))) for k in (2, 3))
        a = second - first
        out.append((a, first - 2 * a))
    return out


def certificate(path):
    """Check the law on every change of a family's certificate: [(parity, stage, law holds, sign of the family)]."""
    from .diagrams import over_enters_at_b
    from .twist import twisted
    out = []
    data = json.loads(Path(path).read_text())
    for parity in (0, 1):
        for number, stage in enumerate(data["stages"]):
            sides = []
            for changed in (False, True):
                values = []
                for n in (4, 6, 8):
                    pd = [list(x) for x in twisted(stage["pd"], stage["twist"], n + parity + stage.get("offset", 0), stage["axis"])]
                    c = stage.get("change", 0)
                    negative = over_enters_at_b(pd[c], 2 * len(pd))
                    if changed:
                        k = 1 if negative else 3
                        pd[c] = pd[c][k:] + pd[c][:k]
                    values.append(alexander(snappy.Link(pd)))
                a = values[1] - values[0]
                assert values[2] - values[1] == a  # linear in the number of twists
                sides.append((a, values[0] - 2 * a))
            (a, b), (a1, b1) = sides
            w = a * b1 - a1 * b
            sign = 1 if pari.subst(w / SQUARE, "t", -1) > 0 else -1
            out.append((parity, number, is_norm(w), -sign if negative else sign))
    return out


def is_norm(w):
    """Is w = +-(t - 2 + 1/t) g(t) g(1/t)?"""
    if w == 0:
        return True
    num = (w / SQUARE).numerator()
    f = pari.factor(num)
    parts = [(f[0][i], int(f[1][i])) for i in range(len(f[0])) if f[0][i].poldegree() > 0 and str(f[0][i]) != "t"]
    if (w / SQUARE).denominator().poldegree() < 0:
        return False
    content = abs(int(pari(f"content({num})")))
    if isqrt(content) ** 2 != content:
        return False
    for p, e in parts:
        r = pari(f"polrecip({p})")
        if r == p or r == -p:
            if e % 2:
                return False
        elif sum(k for q, k in parts if q == r or q == -r) != e:
            return False
    return True


@lru_cache(None)
def _in_s(text):
    """A symmetric Laurent polynomial in t, given as text, as a polynomial in s = t + 1/t."""
    f, out = pari(text), pari("0")
    d = max(f.numerator().poldegree() - f.denominator().poldegree(), 0)
    for k in range(d, -1, -1):
        c = pari(f"polcoeff(({f}) * t^{d}, {d + k})")
        out += c * pari(f"s^{k}")
        f -= c * pari(f"(t + 1/t)^{k}")
    assert f == 0
    return out


def residues(line):
    """The signs e for which e B can be a norm modulo every symmetric factor of A that occurs once.

    Two more changes with a route that is the same for all n need one of them, or such a factor divides every polynomial of the next stage.
    """
    a, b = (_in_s(str(x)) for x in line)
    f = pari.factor(a)
    out = []
    for sign in (1, -1):
        good = True
        for i in range(len(f[0])):
            p, e = f[0][i], int(f[1][i])
            if p.poldegree() < 1 or e % 2 == 0 or str(p) in ("s - 2", "s + 2"):
                continue
            rest = pari(f"({b}) % ({p})")
            if rest == 0:
                continue
            code = f"my(p=subst({p},s,y), P=polredbest(p,1), u=P[2]); if(poldegree(p)==1, my(v=-polcoeff(p,0)/polcoeff(p,1)); " \
                   f"hilbertall({sign}*subst({rest},s,v), v^2-4), " \
                   f"my(nf=nfinit(P[1])); nfhilbert(nf, {sign}*subst(lift({rest}),s,u), u^2-4)==1)"
            if not int(pari(code)):
                good = False
                break
        if good:
            out.append(sign)
    return out


pari("hilbertall(a,b) = {my(P=concat([2], concat(factor(abs(numerator(a)*denominator(a)))[,1]~, factor(abs(numerator(b)*denominator(b)))[,1]~)));"
     "if(hilbert(a,b,0)<1, return(0)); for(i=1,#P, if(P[i]>1 && hilbert(a,b,P[i])<1, return(0))); 1}")


def judge(job):
    """(job, can one more change do, can two more do) for a family, both parities together."""
    _, line = steplaw.lines(*job)
    first, second = steplaw.one_more(line), steplaw.two_more(line)
    if not (first or second):
        return job, False, False
    pair = middle_lines(*job)
    return job, first and all(is_norm(a) for a, _ in pair), second and all(residues(x) for x in pair)


def families(knot, r, costs):
    from .spot import rows
    from .twobridge import same
    g, a0 = knot
    for a in range(-(g // 2), 0):
        if gcd(a, g) == 1 and same(g, a % g, a0):
            for cost in range(costs[0], costs[1] + 1):
                for outer, sign, _ in rows(cost):
                    line = steplaw.lines(Fraction(a, g), r, outer, sign)[1]
                    if line[0] and line[0] % 2 == 0 and line[1] % 2:
                        yield Fraction(a, g), r, tuple(outer), sign


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("knots", nargs="*")
    ap.add_argument("--known", action="store_true")
    ap.add_argument("--cost", type=int, nargs=2, default=(2, 9))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--r", nargs="+", type=Fraction, default=[Fraction(0), HALF])
    ap.add_argument("--list", action="store_true", help="print the families that pass for one more change")
    args = ap.parse_args()
    if args.known:
        for name, (s, r, outer) in KNOWN.items():
            print(name, judge((s, r, tuple(-c for c in outer), -1))[1:])
    from .clasp import two_bridge
    with Pool(args.workers) as pool:
        for name in args.knots:
            for r in args.r:
                jobs = list(families(two_bridge()[name], r, args.cost))
                done = pool.map(judge, jobs, chunksize=20)
                print(name, "r =", r, "families", len(jobs), "one more change", sum(d[1] for d in done), "two more", sum(d[2] for d in done), flush=True)
                if args.list:
                    for job, one, _ in done:
                        if one:
                            print("  ", *job)


if __name__ == "__main__":
    main()
