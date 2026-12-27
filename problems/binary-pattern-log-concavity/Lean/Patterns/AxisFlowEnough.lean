import Patterns.AxisFlowOddAdvance
import Patterns.AxisFlowRequiredMean

/-!
# The required strict mean inequality

Combine the two changes of slot with the change of
order. Their total error is at most 47/40 times
the width times the load. This is strictly smaller
than the allowed margin for every finite n.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem mean_finish (hp : 0 < x) (hs : 0 < y) (hn : 0 < z)
    (hh : t*z=x*y) (ha : x ≤ u) (hv : u-47/40*x*t ≤ v) :
    u*(z-3/2*x*y) < z*v := by
  have hl := mul_le_mul_of_nonneg_right ha (mul_pos hp hs).le
  linarith only [congrArg (x * ·) hh,hl,mul_le_mul_of_nonneg_right hv hn.le,
    show 0 < x^2*y by positivity]

theorem LongRange.enough (h : LongRange p n r s) (m : Model Z)
    (hw : m.p=(p:ℝ)) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (ho : r%2=1) : EnoughMean m p n r s := by
  have hs := h.order
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have h₁ := h.odd_advance m hw hb hx ho
  have h₂ := h.charge m (Nat.le_succ i)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.hp)
  have hn := h.toReserve.positive
  have ha : (p:ℝ) ≤ baseline m i+baseline m (i+1)+1 := by
    linarith only [(baseline_band m hb i).1,(baseline_band m hb (i+1)).1,hw]
  rw [EnoughMean,Nat.add_sub_cancel,Nat.add_sub_cancel,hw]
  apply mean_finish hp (Nat.cast_pos.mpr (Nat.succ_pos j)) (Nat.cast_pos.mpr hn)
    (load_eq hn p (j+1)) ha
  linarith only [h₁,h₂]

end Patterns.Weighted.AxisFlow
