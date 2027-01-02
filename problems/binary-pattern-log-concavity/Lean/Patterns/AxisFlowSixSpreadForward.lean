import Patterns.AxisFlowSixSpreadZero

/-!
# The forward interior at width six

Before time 3q use the polynomial comparison and afterwards use the ratio from the reverse estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem forward (F : PairFrame 6 k s r w i j)
    (ht : n=sliceStart 6 s r i a+t) (hv : n=sliceStart 6 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) (hu : 2*L ≤ 2*(t:ℝ)+4*(i-j:ℕ)+2) :
    let S := raisedRaw 6 s n r i a
    let T := raisedRaw 6 s n w j a
    S.mid*T.mid < S.lo*T.hi → S.hi*T.lo ≤ S.lo*T.hi →
    Balanced k i j L S T := by
  intro S T hf hh
  have hp : S.forward T := hf
  obtain ⟨hr,_,_,hn⟩ := F.raised_forward_range hp
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hn
  have hb' : n=sliceStart 6 s w j a+(b+2) := by omega
  have hj := F.lt
  have hs := F.score.trans F.free
  have hk := F.free
  have h₁ := F.left
  have h₂ := F.left_le
  have hd : 1 ≤ i-j := by omega
  have hq : 1 ≤ r-2*i := by omega
  rcases lt_or_ge t (3*(r-2*i)) with h|h
  · have hl : 0 ≤ L := by
      linarith only [hm,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
    obtain ⟨early,he,hc⟩ := short (by omega : 1 ≤ s) hk F.free_le
      (by omega : j ≤ k+1) hq hd (by omega) h hl (by linarith only [hu]) (by omega) (by omega)
    rw [Nat.add_sub_of_le hj.le,show r-2*i+i=r-i by omega] at hc
    have hx := cross F early hr ht hb' he
    exact pay_ratio F (by omega) ht hv hm (factor_pos early (by omega) hq hd t) hc hx (hh.trans hx)
  have hx := cross F false hr ht hb' (by simp)
  have hy := SixCheck.long_ratio hq hd (by omega : r-2*i+2*(i-j) ≤ s+1) h
  obtain ⟨hS,hT⟩ := F.raised a n
  have hz := hx.trans (mul_le_mul_of_nonneg_right hy (mul_nonneg hS.center hT.center))
  exact pay_ratio F (by omega) ht hv hm (by unfold fiveRatio; positivity)
    (ratio_bound F (by omega) t L) hz (hh.trans hz)

end SixSpread

end Patterns.Weighted.AxisFlow
