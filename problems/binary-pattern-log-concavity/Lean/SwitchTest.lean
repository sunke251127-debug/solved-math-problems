import Patterns

/-! Independent regression tests for the column rule and the two
different extremizing-sequence criteria. -/
open Patterns.Weighted
open Patterns.Weighted.Family
open Filter Topology

noncomputable section

private def down (p : ℕ) (hp : 1 ≤ p) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : Family :=
  ⟨true,true,p,0,hp,z,hz,hu⟩

private def unitThree := down 1 le_rfl 1 (by norm_num) le_rfl
private def unitFour := down 2 (by decide) 1 (by norm_num) le_rfl
private def unitFive := down 3 (by decide) 1 (by norm_num) le_rfl

example : unitThree.baseLimit 9 < unitThree.baseLimit 8 := by
  apply (descending_even _ rfl rfl _ (by decide) (by decide)).2.2.mpr
  norm_num [Switch.compareAt,Switch.loss,Switch.pol,effective,model,unitThree,down]

example (k : ℕ) (hk : 10 ≤ k) :
    unitThree.baseLimit k < unitThree.baseLimit (k+1) :=
  descending_default _ rfl rfl k (by omega) (Or.inr hk)

example : unitFour.baseLimit 3 < unitFour.baseLimit 2 := by
  apply (descending_even _ rfl rfl _ (by decide) (by decide)).2.2.mpr
  norm_num [Switch.compareAt,Switch.loss,Switch.pol,effective,model,unitFour,down]

example (k : ℕ) (hk : 1 ≤ k) (h : k ≠ 2) :
    unitFour.baseLimit k < unitFour.baseLimit (k+1) :=
  descending_long _ rfl rfl k hk (by decide) (Or.inl h)

example (k : ℕ) (hk : 1 ≤ k) :
    unitFive.baseLimit k < unitFive.baseLimit (k+1) :=
  descending_long _ rfl rfl k hk (by decide) (Or.inr (by decide))

example (K : ℕ) (hK : 1 ≤ K) :
    ∃! k, K ≤ k ∧ unitThree.baseLimit k = unitThree.best false K :=
  descending_rational_unique _ rfl rfl K hK ⟨1,by norm_num [unitThree,down]⟩

-- The second orientation uses the opposite parity.
private def upDown : Family :=
  ⟨false,true,0,1,by decide,1/3,by norm_num,by norm_num⟩

example (k : ℕ) : upDown.minimizing false 3 k ↔ k=4 := by
  rw [parity_minimizer _ (by norm_num [upDown]) _ (by simp [correction,model,upDown])
    _ _ (by decide)]
  norm_num [index,model,offset,upDown]

example (len col : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ len i ∧ 3 ≤ col i ∧ 0 < upDown.words (len i) (col i)) :
    Tendsto (fun i => upDown.gap false (len i) (col i)) atTop (𝓝 (upDown.best false 3)) ↔
      (∀ᶠ i in atTop, col i = 4) ∧ Tendsto len atTop atTop := by
  have hz : 0 < upDown.z := by norm_num [upDown]
  have hc : upDown.correction false=0 := by simp [correction,model,upDown]
  rw [weighted_three_extremizers _ (by decide) _ (.inl hz) _ (by decide) _ _ hs]
  simp only [upDown.parity_minimizer hz false hc 3 _ (by decide)]
  norm_num [index,model,offset,upDown]

private def zeroDown := down 1 le_rfl 0 le_rfl (by norm_num)

example (len col : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ len i ∧ 1 ≤ col i ∧ 0 < zeroDown.words (len i) (col i)) :
    Tendsto (fun i => zeroDown.gap true (len i) (col i)) atTop (𝓝 1) ↔
      Tendsto (fun i => (col i:ℝ)/len i) atTop (𝓝 0) := by
  have hc : zeroDown.correction true=0 := rfl
  have hh := zeroDown.weighted_three_zero_moving (by decide) rfl true hc 1 le_rfl len col hs
  rw [zeroDown.weighted_three_zero_best (by decide) rfl _ hc _ le_rfl] at hh
  have hr : ∀ᶠ i in atTop, zeroDown.regular (col i) :=
    Eventually.of_forall fun i => Or.inl (by simp [zeroDown,down,offset])
  rwa [and_iff_right hr] at hh
