import Patterns.AxisFlowEdgeReverse

/-!
# A finite score comparison close to the support

Use d in place of the score in the auxiliary comparison.
The central count is positive whenever the upper neighbor
is supported, and increasing the prefactor back to the
original score can only strengthen the conclusion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K p n k j d i a l : ℕ} {c : Center} {x y z w u v b e t : ℝ}

theorem upgrade_score (hd : d ≤ k) {q : ℝ} (h : 1 < ((d:ℝ)+1)*q) :
    1 < ((k:ℝ)+1)*q := by
  have hp : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans h) (by positivity)
  apply h.trans_le
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hd) le_rfl) hp.le

theorem edge_gap (hp : 4 ≤ c.p) (hd : 3 ≤ d) (hk : d ≤ c.k)
    (hn : c.n ≤ 2*c.k+d) (hz : 0 ≤ z) (hx : 1/2 ≤ x) (hu : x ≤ 1)
    (hh : (c.n:ℝ)*x ≤ 2*(c.k:ℝ)-2)
    (ha : 16*((d:ℝ)+2)*rowError c 2 x z ≤ 1) : 1 < c.gap z := by
  have h₀ : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have h₁ : 2 ≤ c.p := by omega
  have h₂ : 2 ≤ c.k := by omega
  have h₃ : 0 ≤ x := by linarith only [hx]
  have hl : 2 ≤ (c.p:ℝ)*x :=
    le_trans (by norm_num : (2:ℝ) ≤ 4*(1/2))
      (mul_le_mul (by exact_mod_cast hp) hx (by norm_num) (by positivity))
  by_cases h : c.three
  · have hm := ((c.three_iff hz h₁).mp h).2.1
    have he : 0 ≤ rowError c 2 x z := allowance_nonnegative hu hz _ _ _
    have hb := (sub_pos.mp (short_fourth h₀ he ha).1).le
    have hL := (bounds_at le_rfl h₁ h₂ h₃ hu hz hl hh hb (i:=c.k-1) le_rfl (by omega)).2
    have hM := (bounds_at le_rfl h₁ h₂ h₃ hu hz hl hh hb (i:=c.k) (by omega) (by omega)).1
    have hR := (bounds_at le_rfl h₁ h₂ h₃ hu hz hl hh hb (i:=c.k+1) (by omega) le_rfl).2
    obtain ⟨hj,_,h₄,h₅⟩ := neighbors_degree c
    have hv : degreeAt c (c.k-1)+4 ≤ c.n := by
      rw [← h₅]
      cases hb : c.base <;> cases hs : c.start <;>
        simp [Center.three,degreeAt,degreeShift,rowShift,hb,hs] at h ⊢ <;> omega
    rw [h₄] at hM
    rw [h₅] at hR
    apply upgrade_score hk
    exact short_combine h₀ he ha (c.row_nonneg _ hz) hm (c.row_nonneg _ hz)
      (LongPattern.shift_nonnegative _ _ _) hL hM hR (reverse_minor hd hv (by omega))
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun hh => h ((c.support_fixed hz h₁ _).mp hh)) (c.row_nonneg _ hz)
  simp only [Center.gap,hr,mul_zero,zero_div,sub_zero,mul_one]
  have hv : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  linarith only [hv]

end Patterns.Weighted.AxisFlow
