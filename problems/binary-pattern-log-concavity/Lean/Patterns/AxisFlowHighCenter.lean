import Patterns.AxisFlowHighMix

/-!
# Second moments at the parent center

The centered inequality is homogeneous in the
row mass. A change of center by at most half
a width uses the single-step allowance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.spread_nn (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r i a) (hh : h ≤ s) : 0 ≤ spread (tier m p n i a) h :=
  (variance_bound m H.hp (by omega) ha.1 (ha.room H) (hh.trans H.upper)).1

theorem HighRange.around_iff (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    HighMoment m p n r i a h ↔ around (tier m p n i a) h (highCenter p n i a h) ≤
      highLimit r i*(p:ℝ)^2*tier m p n i a h := by
  have hf := H.row_pos m ha (hh.trans (Nat.le_succ _))
  have hg := H.row_pos m ha (Nat.succ_le_succ hh)
  rw [around_eq hf hg,HighMoment]
  exact ⟨fun ht => mul_le_mul_of_nonneg_right ht hf.le,fun ht => le_of_mul_le_mul_right ht hf⟩

theorem HighRange.recenter (H : HighRange p n r s) (ha : HighPlace p r i a) (hh : h ≤ s)
    (ht : HighMoment m p n r i a h) (hd : |highCenter p n i a h-x| ≤ (p:ℝ)/2) :
    around (tier m p n i a) h x ≤ (highLimit r i+250000)*(p:ℝ)^2*tier m p n i a h := by
  have hf := H.row_pos m ha (hh.trans (Nat.le_succ _))
  have hg := H.row_pos m ha (Nat.succ_le_succ hh)
  rw [around_eq hf hg]
  exact mul_le_mul_of_nonneg_right
    (high_move (Nat.cast_nonneg p) (H.spread_nn m ha hh) (H.ceiling ha.1) ht hd) hf.le

theorem high_move_center (ha : a ≤ d) (hd : d ≤ a+p) (n i h : ℕ) :
    |highCenter p n i d h-highCenter p n (i+1) a h| ≤ (p:ℝ)/2 := by
  have hl : (a:ℝ) ≤ d := by exact_mod_cast ha
  have hu : (d:ℝ) ≤ (a:ℝ)+p := by exact_mod_cast hd
  rw [abs_le]
  unfold highCenter
  push_cast
  constructor <;> linarith only [hl,hu]

end Patterns.Weighted.AxisFlow
