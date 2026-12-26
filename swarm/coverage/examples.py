"""Reproduce the coverage split estimates and check the dominator calculation."""
from pathlib import Path
import runpy

Graph = runpy.run_path(str(Path(__file__).with_name("estimate.py")))["Graph"]

SIZES = "MLC.Bd.sizes₁"
FIRST = (
    "MLC.theorem31_min",
    "MLC.Sib21.prop215_actualW",
    "MLC.RecordWire.recordInputsW",
    "MLC.Bd.primitive_sizes₁",
)
SECOND = (
    "NoWanderingDomains.mrmt_exists",
    "NoWanderingDomains.beltrami_higher_integrability",
    "NoWanderingDomains.isQCAnalytic_of_isQCGeometric",
    "MLC.exists_rootExt",
    "MLC.Transport.motion123",
    "MLC.ArmTen.prop_107'",
    "MLC.ArmWire.exists_center113",
    "MLC.ContainB.transported_hl",
)
BOUNDED_INPUTS = (
    "MLC.Ck.out",
    "MLC.Tn.dht",
    "MLC.waveBd",
    "MLC.Bus.dlfib_of_wave",
    "MLC.Nc.al",
    "MLC.Ct.countGoal_53",
)


def main():
    g = Graph(Path.cwd(), Path(".lake/coverage-audit/proof-dependencies.jsonl"))

    def measure(label, roots, assumptions=()):
        targets = {g.declaration(name) for name in roots}
        root = g.join(targets)
        skip = g.cut(assumptions)
        size = g.footprint(root, skip)
        print(f"{size:>10}  {label}")
        savings = g.savings(root, skip)
        if size != savings[root]:
            raise ValueError(f"Wrong total for {label}")
        # Remove each leading candidate explicitly and recompute the union.
        ranked = sorted(((savings[v], v) for i, v in g.proofs.items()
                         if i not in targets and g.rows[i][4] and savings[v]), reverse=True)
        for saved, node in ranked[:5]:
            if saved != size - g.footprint(root, skip | {node}):
                raise ValueError(f"Removal mismatch for {label}")
        return size

    a, b = "CoverageSplit.large", "CoverageSplit.bounded"
    measure("Original coverage", ["ScienceJournal.coverage"])
    measure("Final argument", ["CoverageSplit.with_contacts"])
    left = measure("Unbounded ratios", [a])
    right = measure("Bounded ratios", [b])
    both = measure("Union of both proofs", [a, b])
    print(f"{left+right-both:>10}  Overlap")
    measure("Assembly", ["CoverageSplit.assembled"])
    measure("Assembly given both results", ["CoverageSplit.assembled"], [a, b])
    measure("Unbounded ratios given sizes₁", [a], [SIZES])
    measure("Bounded ratios given sizes₁", [b], [SIZES])
    measure("Bounded ratios given six results", [b], BOUNDED_INPUTS)
    measure("sizes₁", [SIZES])
    measure("First group", FIRST)
    measure("Second group", SECOND)
    measure("sizes₁ given the two groups", [SIZES], FIRST + SECOND)


if __name__ == "__main__":
    main()
