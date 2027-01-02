"""Regenerate the final eleven order-ten ledgers and group independent proofs.

The source labels are module names used by the small generators. A packet
only contains sources of one family with equal dependency depth. Thus no
source imports another member of its packet. Lean sections isolate options
and open namespaces. Keep the rule independent of the build environment.
"""
from collections import defaultdict
from functools import lru_cache
from importlib import import_module
import re
from lean_centre12 import OUTPUT, check

BUILDERS = (
    "lean_cliff_stock", "lean_cliff_price", "lean_cliff_panels", "lean_cliff_pages",
    "lean_reef_frames", "lean_reef_panels", "lean_reef_pages",
    "lean_gable_price", "lean_gable_panels", "lean_gable_cover",
)

# These names are imported by handwritten modules.
ANCHORS = set("""
CliffFringe26n0 CliffIn26 CliffIn26g0 CliffIn26g25 CliffIn26g50 CliffTiny
GableArms13 GableArms20 GableArms27 GableArms29 GableSeed14 GableSeed22 GableSeed5
CliffOut11 CliffOut25 CliffOut26 CliffOut31 CliffFringe25 CliffFringe31
GableDoors13 GableDoors20 GableDoors27 GableDoors29 GableDoors32
ShoreTree11 ShoreTree12 ShoreTree24 ShoreTree25 ShoreTree26 ShoreTree31
""".split())
DUAL = ("GablePanel", "ReefPanel", "GableTag", "GableCost", "CliffDeep",
        "ReefBase", "GableBase", "GablePass")
# Each cap bounds the number of independent sources per Lean process.
# Proofs with many kernel reductions are cut more finely than data tables.
CAP = {
    "CliffArm": 1, "CliffIn": 28, "CliffFixed": 2, "CliffFringe": 14, "CliffOut": 4,
    "CliffDeep": 4, "CliffTag": 3, "CliffLeft": 8, "CliffRight": 6, "CliffTwo": 5,
    "CliffLink": 4, "CliffPay": 2, "CliffPage": 8, "ReefTips": 5, "ReefBase": 2,
    "ReefTriple": 4, "ReefLarge": 3, "ReefLink": 6, "ReefCover": 1, "ReefBunch": 14,
    "ReefPage": 8, "ReefPanel": 6, "ReefFee": 6, "ReefRoll": 2, "GableBase": 3,
    "GableCost": 5, "GablePanel": 8, "GableTag": 2, "GableAtlas": 2, "GablePass": 3,
    "GablePair": 8,
}
IMPORT = re.compile(r"^import (\w+)\n", re.M)


def packets(raw):
    if not ANCHORS <= raw.keys():
        raise ValueError(sorted(ANCHORS-raw.keys()))
    edges = {n: IMPORT.findall(code) for n, code in raw.items()}
    ungrouped = ANCHORS

    @lru_cache(None)
    def depth(n):
        if n not in edges:
            return 0
        return 1 + max((depth(i) for i in edges[n]), default=0)

    by_group = defaultdict(list)
    for n in sorted(raw, key=lambda n: re.sub(r"\d+", lambda m: m[0].zfill(5), n)):
        if n not in ungrouped:
            by_group[depth(n), re.match("[A-Za-z]+", n)[0]].append(n)

    def chunks(names):
        members, size = [], 0
        for n in names:
            v = len(raw[n]) + 1900*len(re.findall(r"^(?:theorem|lemma) ", raw[n], re.M))
            if members and (size+v > (210000 if n.startswith(DUAL) else 280000)
                            or len(members) >= CAP[re.match("[A-Za-z]+", n)[0]]):
                yield members
                members, size = [], 0
            members.append(n)
            size += v
        if members:
            yield members

    groups = {n: [n] for n in sorted(ungrouped)}
    for (d, family), names in sorted(by_group.items()):
        for i, members in enumerate(chunks(names)):
            name = f"{family}Book{d}x{i}"
            if name in groups or name in raw:
                raise ValueError(name)
            groups[name] = members
    move = {n: dest for dest, group in groups.items() for n in group}
    if set(move) != set(raw) or sum(map(len,groups.values())) != len(raw):
        raise ValueError("Missing or repeated labels")
    for dest, group in groups.items():
        imports = sorted({move.get(p,p) for n in group for p in edges[n]})
        if dest in imports:
            raise ValueError(dest)
        lines = ["import "+p for p in imports]
        for n in group:
            text = IMPORT.sub("", raw[n]).strip()
            if dest in ungrouped:
                lines.extend(["",text])
            else:
                lines.extend(["","section","-- Source "+n,text,"end"])
        yield dest, "\n".join(lines)+"\n"


def main():
    for builder in BUILDERS:
        import_module(builder).main()
    raw = OUTPUT.copy()
    OUTPUT.clear()
    OUTPUT.update(packets(raw))
    print("Grouped", len(raw), "source units into", len(OUTPUT), "Lean modules")


if __name__ == "__main__":
    check(main)
