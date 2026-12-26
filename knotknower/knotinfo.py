"""Prime knots from KnotInfo, each with both mirror images.

A signed knot is (name, +1) for the diagram KnotInfo draws and (name, -1) for
its mirror image. Amphichiral knots only appear with +1.
"""
from ast import literal_eval
from dataclasses import dataclass
from functools import lru_cache

from database_knotinfo import link_list


@dataclass(frozen=True)
class Knot:
    name: str
    crossings: int
    u_low: int
    u_high: int
    signature: int
    tau: int
    s: int
    steps: tuple  # signature function: ((angle/pi, value just after), ...)
    torsion: tuple  # ((n, H_1 of the n-fold cyclic branched cover), ...)
    amphichiral: bool
    pd: tuple

    @property
    def u_known(self):
        return self.u_low == self.u_high

    @property
    def signs(self):
        return (1,) if self.amphichiral else (1, -1)


def _range(text):
    value = literal_eval(str(text).strip())
    return (value[0], value[-1]) if isinstance(value, list) else (value, value)


def _parse(row):
    low, high = _range(row["unknotting_number"])
    steps = literal_eval(row["signature_function"])
    steps = () if steps in ([0], []) else tuple((x[0], x[1][2]) for x in steps)
    return Knot(
        name=row["name"], crossings=int(row["crossing_number"]), u_low=low, u_high=high,
        signature=int(row["signature"]), tau=int(row["ozsvath_szabo_tau_invariant"]),
        s=int(row["rasmussen_invariant"]), steps=steps,
        torsion=tuple((n, tuple(t)) for n, t in literal_eval(row["torsion_numbers"])),
        amphichiral="amphicheiral" in row["symmetry_type"],
        pd=tuple(map(tuple, literal_eval(row["pd_notation"]))),
    )


@lru_cache(None)
def load(max_crossings=10):
    rows = [r for r in link_list() if str(r["crossing_number"]).isdigit()]
    return {r["name"]: _parse(r) for r in rows if 3 <= int(r["crossing_number"]) <= max_crossings}


@lru_cache(None)
def unknotting_ranges():
    """name -> (low, high) for every KnotInfo knot that has an entry."""
    out = {}
    for r in link_list():
        try:
            out[r["name"]] = _range(r["unknotting_number"])
        except (ValueError, SyntaxError, TypeError):
            pass
    return out
