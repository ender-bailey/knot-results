"""Which arms are the outsides made of, in the two middle stages of a family?

    python -m knotknower.arms results/certificates/family_5_1_8_2.json

The double branched cover of the outside of the free spot has a group with two generators and one relator here.
- a^p b^q: two arms of orders p and q beside the free spot.
- A relator that becomes a^p d^q after setting b^k = a d: two arms of orders p and q, glued to an arm of
  order k beside the free spot. The curve a d runs once along the boundary of the first part.
This reads the arms off the group. It is an explanation, not part of any proof. See docs/families.md.
"""
import json
import sys
from itertools import groupby

from .ball import covers


def reduced(word):
    """Free and cyclic reduction. Capital letters are inverses."""
    out = []
    for c in word:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    while len(out) > 1 and out[0] == out[-1].swapcase():
        out = out[1:-1]
    return "".join(out)


def powers(word):
    """Orders (p, q) if the word is a product of a power of one letter and a power of another, else None."""
    parts = [(c.lower(), len(list(g))) for c, g in groupby(word)]
    if len(parts) == 2 and parts[0][0] != parts[1][0]:
        return tuple(sorted(n for _, n in parts))
    return None


def arms(relator):
    """((p, q), k) as above, with k = None for two arms beside the free spot. None if it has neither form."""
    word = reduced(relator)
    for i in range(len(word)):
        if powers(word[i:] + word[:i]):
            return powers(word[i:] + word[:i]), None
    swap = str.maketrans("abAB", "baBA")
    for turned in (word, word.translate(swap)):
        for i in range(len(turned)):
            cyclic = turned[i:] + turned[:i]
            for k in range(2, len(word)):
                for curve in ("ad", "DA"):
                    new = cyclic.replace("b" * k, curve).replace("B" * k, curve.swapcase()[::-1])
                    if "b" not in new.lower() and powers(reduced(new)):
                        return powers(reduced(new)), k
    return None


def outside(entry, tries=30):
    """The arms of the outside in one stage of a certificate."""
    for cover in covers(entry, 0):
        for _ in range(tries):
            group = cover.fundamental_group()
            if len(group.generators()) == 2 and len(group.relators()) == 1:
                found = arms(group.relators()[0])
                if found:
                    return found
            cover.randomize()
    return None


if __name__ == "__main__":
    with open(sys.argv[1]) as file:
        stages = json.load(file)["stages"]
    for number, entry in enumerate(stages[1:], 1):
        found = outside(entry)
        print(f"after {number} change(s):", "not recognised" if found is None else
              f"arms {found[0]}" + (" beside the free spot" if found[1] is None else
                                    f", glued to an arm of order {found[1]} beside the free spot"))
