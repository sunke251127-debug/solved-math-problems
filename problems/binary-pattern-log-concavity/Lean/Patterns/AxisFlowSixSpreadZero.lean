import Patterns.AxisFlowSixSpreadTurn

/-!
# The two endpoints when the center is zero

Use the raw endpoint bounds before multiplying by the score lift. The spread term vanishes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem zero_left (F : PairFrame 6 k s r w i j) (L : ℝ)
    (hm : (raisedRaw 6 s n r i a).mid=0) :
    Balanced k i j L (raisedRaw 6 s n r i a) (raisedRaw 6 s n w j a) := by
  have hh : (rawSlice 6 s n r i a).mid=0 := hm
  have h₀ : ScoreSlice.Pays k i j (SlotDelay.charge k j) 0
      (rawSlice 6 s n r i a) (rawSlice 6 s n w j a) := by
    apply F.pay n a (SlotDelay.charge_pos k j).le le_rfl
    · intro _ _ h
      simp [hh] at h
    · intro _ _ h
      simp [hh] at h
    · exact fun h hn => (SixEdge.ends F n a).1 h (by omega)
    exact (SixEdge.ends F n a).2
  have h := (ScoreSlice.pays_iff F.ranges.2.2.2.2).mp h₀
  simp only [Balanced,raisedRaw,ScoreSlice.excess,ScoreSlice.raised,hh,zero_mul,
    mul_zero,add_zero,zero_div] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (score_lift_pos F.ranges.2.1).le]

end SixSpread

end Patterns.Weighted.AxisFlow
