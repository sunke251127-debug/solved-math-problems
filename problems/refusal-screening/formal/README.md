# Lean verification

The sources use Lean 4.28.0 and the corresponding pinned Mathlib release. In this directory run

```bash
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lake exe cache get "${modules[@]}"
python3 -u check.py --lean "$(elan which lean)" --mathlib .lake/packages/mathlib
```

The [workflow](../../../.github/workflows/refusal-screening.yml) runs on a GitHub-hosted Linux runner. The checker builds in an empty temporary directory and checks the exact declaration list in [Audit.lean](Audit.lean). It rejects local placeholders, unexpected warnings and reported axioms outside `propext`, `Classical.choice` and `Quot.sound`. The imported Lean and Mathlib environment is trusted.

The development separates the decision game, batches, set pairs and minimal hitting sets. The scope of any particular machine check is its Lean statement. In particular [HitDual.lean](HitDual.lean) and [HitGap.lean](HitGap.lean) concern the finite-universe reduction and the bound outside a critical support. They do not assert the exterior-algebra inequality, the entire two-parameter asymptotic formula or its equality classification.
