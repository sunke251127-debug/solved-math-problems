import Patterns.AxisFlowSevenEarly

/-!
# A uniform upper bound on the forward product

The product comparison separates neighboring indices and
then distinguishes early from later steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem advance (F : PairFrame 7 k s r w i j)
    (hl : (raisedRaw 7 s n r i a).forward (raisedRaw 7 s n w j a))
    (ht : n=sliceStart 7 s r i a+t) :
    (raisedRaw 7 s n r i a).lo*(raisedRaw 7 s n w j a).hi ≤
      lead s (r-2*i) t (i-j)*
        ((raisedRaw 7 s n r i a).mid*(raisedRaw 7 s n w j a).mid) := by
  obtain ⟨hr,_,_,hn⟩ := F.raised_forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hn
  have hv' : n=sliceStart 7 s w j a+(v+2) := by omega
  have he := (F.direct_range (by decide) ht hv').2.1
  have hj := F.lt
  have hk := F.free
  have hs := F.score.trans hk
  have hb := F.left_le
  have hw := F.near
  have hm := (F.raised_middle hl ht).le
  have hq : 1 ≤ r-2*i := by omega
  have hh : r-2*i+1 ≤ s := by omega
  have h₁ : r-2*i-1+2*(i-j) ≤ s := by omega
  have h₂ : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  unfold lead
  by_cases hu : i-j=1
  · rw [if_pos hu]
    have hp := unit_factor hs (by omega : r-2*i-1+2 ≤ s)
      (by omega : r-2*i-1+2 ≤ w-2*j) (by omega : v ≤ t+4)
    have ha := F.placed_transfer hr ht hv' hp
    rw [hu,Nat.cast_one] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (unit_ratio hh t) hm)
  rw [if_neg hu]
  by_cases hy : t+5*(i-j) ≤ s+(r-2*i)
  · rw [if_pos hy]
    have hp := early_factor hs h₁ h₂ (by omega : v ≤ t+5*(i-j)) (by omega)
    exact (F.placed_transfer hr ht hv' hp).trans
      (mul_le_mul_of_nonneg_right (early_ratio hq hh (i-j) t) hm)
  rw [if_neg hy]
  have hp := WindowSlope.factor (by decide : 5 ≤ 7) hs h₁ h₂ (by omega : v ≤ t+(7-2)*(i-j))
  exact (F.placed_transfer hr ht hv' hp).trans
    (mul_le_mul_of_nonneg_right (late_ratio hq hh (i-j) t) hm)

end Seven

end Patterns.Weighted.AxisFlow
