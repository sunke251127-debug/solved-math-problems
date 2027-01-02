import Patterns.JointActive
import Patterns.ContactPolynomial

/-!
# No finite center follows the odd branch identically

For scores at least the first retained odd j we test at unit weight.
The only remaining score is j-1. Three orientations admit the degree
obstruction. In the fourth the tiling index is already j and a strict
comparison at unit weight again suffices.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Low Family Polynomial

variable {P K j : ℕ} {c : Center}

theorem odd_below (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) : oddGap j x < scale 1 j := by
  apply lt_of_lt_of_eq (oddGap_strict hj le_rfl hx)
  simp [oddGap,Switch.loss,show j ≠ 0 by omega]

/-- If the row index is shifted up to j, the degree shift is zero.
The strict comparison uses the odd branch itself, even if the flat
branch is smaller at unit weight. -/
theorem shifted_strict (hp : 1 ≤ P) (ho : j%2 = 1) (hl : P ≤ c.p)
    (hs : rowShift c = 1) (hj : c.k + 1 = j) (hi : 0 < c.row 1 c.k) :
    oddGap j (1/(P:ℝ)^2) < c.gap 1 := by
  let w := c.atWeight 1 zero_le_one
  let a := shortest P hp 1 zero_le_one
  have hd : w.model.degreeShift = 0 := by
    unfold rowShift at hs
    cases hb : c.base <;> cases h : c.start <;> simp [w,Center.atWeight,Family.model,hb,h] at hs ⊢
  have hr : c.k + w.model.rowShift = j := by
    change c.k + rowShift c = j
    rw [hs,hj]
  have ht := odd_strict w.model c.hk (hr.symm ▸ ho) hd
  dsimp only at ht
  rw [hr] at ht
  have h : a.model.p ≤ w.model.p := by
    simp only [a,w,shortest,Center.atWeight,Family.model,Nat.cast_zero,add_zero]
    exact_mod_cast hl
  have hm := mass_loss_mono w.model a.model h w.model.hb le_rfl j
  refine lt_trans (lt_of_le_of_lt ?_ ht)
    (w.all_column_bound false c.n c.k c.hn c.hk hi)
  rw [← limit_eq a rfl rfl (P:=P) rfl (z:=1) rfl ho,
    shortest_column P hp 1 zero_le_one j (by omega), (Nat.odd_iff.mpr ho).neg_pow,
    mul_neg, neg_div, ← sub_eq_add_neg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) 1) (by unfold scale; positivity)

theorem odd_distinct (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hi : 0 < c.row 1 c.k) :
    (centerLaw c).wedge (oddLaw P (firstOddAtLeast K)) ≠ 0 := by
  let j := firstOddAtLeast K
  have hj : 1 ≤ j := firstOddAtLeast_pos K hk
  have ho : j%2 = 1 := firstOddAtLeast_odd K
  have hn := center_den c hi
  intro h
  have he : c.gap 1 = oddGap j (1/(P:ℝ)^2) := by
    have hh := (Law.wedge_iff hn (odd_den P j zero_le_one)).mp (by rw [h,map_zero])
    rw [center_value c hi,odd_value P j zero_le_one] at hh
    exact hh
  rcases le_or_gt j c.k with hle|hlt
  · have hu := unit_strict hp hj ⟨zero_le_one,le_rfl⟩ c ⟨hc.1,hle⟩ hi
    rw [reference,show firstOddAtLeast j = j by simp [firstOddAtLeast,ho],
      min_eq_right (odd_below hj (by positivity)).le] at hu
    exact hu.ne' he
  have hl : c.k + 1 = j := by
    have h₁ : j ≤ K+1 := odd_le_succ K
    have h₂ := hc.2
    omega
  by_cases hs : rowShift c = 0
  · obtain ⟨ha,hb⟩ := center_degree c
    rw [hs,add_zero] at ha hb
    have hf : (centerLaw c).den ≠ 0 := fun h0 => hn.ne' (by rw [h0,map_zero])
    exact (centerLaw c).odd_distinct hp hf (ha.trans_lt hlt) (hb.trans_lt hlt) h
  have h₁ : rowShift c = 1 := by
    unfold rowShift at hs ⊢
    split <;> simp_all
  exact (shifted_strict hp ho hc.1 h₁ hl hi).ne' he

end Patterns.Weighted.Joint
