"""Test the hypothesis `OwensDonaldson` of lean/KnotCert/Crowd.lean against known unknotting numbers.

    g++ -O2 -o /tmp/latticefit lean/tools/latticefit.cpp
    python lean/tools/onetheorem.py 10

For every KnotInfo diagram up to that many crossings and each colouring whose Goeritz form is definite, with the sign opposite to
the signature 2m in size, the hypothesis says: if u = m, the form fits into the lattice of its rank plus 2m next to m vectors
of square 2 without common coordinates. This counts what fits. A knot with u = m that does not fit would refute it. As a
control, it does the same for the form with the other sign, where nothing is claimed.
"""
import subprocess
import sys
from collections import Counter

import numpy as np

from certify import layout
from knotknower.knotinfo import load
from lower_bound import correction, face_vectors, form, painted


def cases(limit):
    for name, k in load(limit).items():
        bits = layout(k.pd)[0]
        for flip in (False, True):
            b = painted(bits, flip)
            faces = face_vectors(k.pd, b)
            G = np.array([[form(k.pd, b, v, w) for w in faces] for v in faces])
            drop = int(np.argmax(abs(np.diag(G))))
            G = np.delete(np.delete(G, drop, 0), drop, 1)
            values = np.linalg.eigvalsh(G)
            plus, minus = int((values > 1e-9).sum()), int((values < -1e-9).sum())
            signature = plus - minus - correction(b)
            if (plus and minus) or not signature:
                continue
            e, m = -1 if minus else 1, abs(signature) // 2
            order = np.argsort(np.diag(e * G), kind="stable")
            claimed = signature == -2 * m * e
            assert not claimed or e * correction(b) == len(G) + 2 * m
            line = f"{name}/{int(flip)} {m} {len(G)} {len(G) + 2 * m} " + " ".join(map(str, (e * G)[np.ix_(order, order)].flatten()))
            yield line, claimed, "u = m" if k.u_high == m else "u > m" if k.u_low > m else "u unknown"


if __name__ == "__main__":
    found = list(cases(int(sys.argv[1]) if len(sys.argv) > 1 else 9))
    out = subprocess.run(["/tmp/latticefit"], input="\n".join(f[0] for f in found), text=True, capture_output=True, check=True).stdout
    counts = Counter()
    for (_, claimed, kind), line in zip(found, out.splitlines(), strict=True):
        counts["the hypothesis applies" if claimed else "control: other sign", kind, line.split()[1]] += 1
        assert not (claimed and kind == "u = m" and line.endswith("none")), line
    for key, n in sorted(counts.items()):
        print(n, *key, sep=" | ")
