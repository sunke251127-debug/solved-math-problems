import Patterns.AxisRecovery
import Patterns.AxisTable

/-! Regression tests for the literal model, one-sided comparison and
the exact integer certificate. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Set Filter Topology

-- At equality j = P the coefficient never reaches zero.
example : cap 5 4 = Ici 0 := cap_unbounded (by decide) (by decide) (by decide)

example (P K : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (1:ℝ)/2 ∈ valid P K := unit_valid hp hk ⟨by norm_num,by norm_num⟩

-- Two separated failures of different rows would require a third interval.
example : ¬ AtMostTwo (Icc 0 1 ∪ ({2,3} : Set ℝ)) := by
  intro h
  apply h.no_alternation
  refine ⟨3/2,2,5/2,3,?_⟩
  norm_num [Set.mem_Icc]

-- The second component may be a single point or a ray.
example : AtMostTwo (Icc 0 1 ∪ ({2} : Set ℝ)) := by
  exact .inr ⟨1,2,le_rfl,by norm_num,.inr ⟨2,le_rfl,by rw [Icc_self]⟩⟩

example : AtMostTwo (Icc 0 2 ∪ Ici 3) :=
  .inr ⟨2,3,by norm_num,by norm_num,.inl rfl⟩

-- A corner at the contact is allowed. The derivative to the right is +1.
example : ∀ᶠ x in 𝓝[<] (2:ℝ), 0 < |2-x| := by
  apply Drops.left_pos (f := fun x => |2-x|) _ (by norm_num)
  refine ⟨-1,?_,by norm_num⟩
  apply (((hasDerivAt_id' (2:ℝ)).const_sub 2).hasDerivWithinAt).congr
  · intro x hx
    exact abs_of_nonneg (sub_nonneg.mpr (show x < 2 from hx).le)
  · norm_num

-- The infinite family and the endpoint cases are retained in the deduction.
example {P K : ℕ} (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K) (d : Contacts P K)
    (hr : Restoration d) (hl : LongAlternative P K) :
    AtMostTwo (valid P K) ∧ valid P K = d.segment ∩ longer P K :=
  ⟨d.two_intervals hp hu hk hr hl,d.factor hp hu hk hr⟩

open Patterns.Weighted.Axis.IntegerTest

-- These exact checks reject an incorrect adjacent score and locate the right one.
example : ¬ Check 3 9 13046067250831554 13046067250831555 (10^14) := by decide +kernel

example : ∃ w ∈ Ioc (13046067250831554/10^14) (13046067250831555/10^14), SoleRoot 3 7 w := by
  have h := certify (show Check 3 7 13046067250831554 13046067250831555 (10^14)
    by decide +kernel)
  norm_num at h ⊢
  exact h

example : table.length = 25 := by decide +kernel

example : ∃ w ∈ Ioc (5142410143649292545105455/10^14)
    (5142410143649292545105456/10^14), SoleRoot 500 867 w := by
  let r : Row := ⟨500,867,5142410143649292545105455,5142410143649292545105456⟩
  have hr : r ∈ table := by decide +kernel
  have h := (table_correct r hr).2
  norm_num [r] at h ⊢
  exact h

-- A bounded activity interval is handled uniformly in the score.
example : ∀ᶠ j in atTop, ∀ z ∈ Icc (0:ℝ) (10^30), 0 < firstCoeff 25 j z :=
  high_scores (by decide) (by positivity)
