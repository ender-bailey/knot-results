"""Fast search for one to three crossing changes that undo a knot. The work is done by walk.cpp.

    steps, knots = undo(pd, changes=2, seconds=4, seed=1)

`steps` shows that u is at most `changes` and has the form that `clasp` saves, or is None. With two changes, `knots` lists some of
the different knots N that turned up one change away and could have u = 1 by signature and linking form, as
(big diagram, crossing, diagram of N). Finding nothing proves nothing.
"""
import subprocess

import snappy

from .diagrams import change_crossing
from .embeddings import program
from .published import is_unknot

LARGEST = 50  # crossings of the start. walk.cpp has room for 64
SLACK = 10  # how many more crossings the walk may use


def _pd(text):
    numbers = [int(x) for x in text.split("s")[0].split()]
    return [numbers[1 + 4 * i:5 + 4 * i] for i in range(numbers[0])]


def walk(pd, changes, seconds, seed=1, slack=SLACK, keep=0, sealed=-1, axis=0):
    """The output of walk.cpp: (steps, knots), with steps = [(diagram, crossing)] or None.

    With a sealed crossing the steps are (diagram, crossing, sealed crossing, axis), and hold for any tangle there.
    """
    if not 3 <= len(pd) <= LARGEST:
        raise ValueError(f"{len(pd)} crossings")
    line = " ".join(map(str, [changes, seconds, seed, len(pd) + slack, keep, sealed, axis, *(x for c in pd for x in c)])) + "\n"
    out = subprocess.run([program("walk")], input=line, text=True, capture_output=True, check=True).stdout
    steps, knots = None, []
    for text in out.splitlines()[:-1]:
        parts = text.replace("H |", "N", 1).split(maxsplit=1)[1].split("|")
        if text[0] == "N":
            knots.append((_pd(parts[0]), int(parts[1]), _pd(parts[2])))
        else:
            steps = [(_pd(d), int(c), *map(int, d.partition("s")[2].split())) for d, c in zip(parts[::2], parts[1::2])]
    return steps, knots


def undo(pd, changes, seconds, seed=1, slack=SLACK, keep=0):
    found, knots = walk(pd, changes, seconds, seed, slack, keep)
    if not found:
        return None, knots
    steps = []
    for i, (diagram, crossing) in enumerate(found):
        after = found[i + 1][0] if i + 1 < len(found) else change_crossing(diagram, crossing)
        steps.append(dict(pd=diagram, change=crossing, after=after))
    if not is_unknot(snappy.Link(after)):
        raise AssertionError("walk.cpp reported a knot that is not undone")
    return steps + [dict(name="0_1", u=0)], knots


def undo_twice(pd, seconds, seed=1, slack=SLACK, keep=0):
    return undo(pd, 2, seconds, seed, slack, keep)
