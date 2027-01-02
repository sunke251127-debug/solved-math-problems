import Patterns.AxisFlowTransportSupport

/-!
# The two possible directions of a positive excess

The diagonal comparison applies to each of the two raw columns.
Consequently both crossed products cannot exceed the central
product at once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

structure ScoreSlice.Sound (S : ScoreSlice) : Prop where
  lower : 0 ≤ S.lo
  center : 0 ≤ S.mid
  upper : 0 ≤ S.hi
  previous : 0 ≤ S.prev
  diagonal : S.lo*S.hi ≤ S.mid^2

theorem raw_sound (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (n i a : ℕ) :
    (rawSlice p s n r i a).Sound := by
  refine ⟨Space.core_nn _ _ _ _ _ _,Space.core_nn _ _ _ _ _ _,Space.core_nn _ _ _ _ _ _,
    Space.core_nn _ _ _ _ _ _,?_⟩
  have he := core_outer hp (show r-1 ≤ r by omega) (s-1) n i a
  rw [show s-1+2=s+1 by omega,Nat.sub_add_cancel hs,Nat.sub_add_cancel hr,← sq] at he
  exact he

variable {S T : ScoreSlice}

theorem ScoreSlice.Sound.cross (hs : S.Sound) (ht : T.Sound) :
    S.lo*T.hi*(S.hi*T.lo) ≤ (S.mid*T.mid)^2 := by
  have he := mul_le_mul hs.diagonal ht.diagonal (mul_nonneg ht.lower ht.upper) (sq_nonneg _)
  linarith only [he]

theorem ScoreSlice.Sound.other (hs : S.Sound) (ht : T.Sound) (hl : S.mid*T.mid < S.lo*T.hi) :
    S.hi*T.lo ≤ S.mid*T.mid := by
  have hn := mul_nonneg hs.center ht.center
  apply le_of_mul_le_mul_left _ (hn.trans_lt hl)
  linarith only [hs.cross ht,mul_le_mul_of_nonneg_right hl.le hn]

theorem ScoreSlice.Sound.paid (hs : S.Sound) (ht : T.Sound) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : S.lo*T.hi ≤ S.mid*T.mid) (hr : S.hi*T.lo ≤ S.mid*T.mid) :
    ScoreSlice.Pays k i j A B S T := by
  have hh : S.excess T ≤ 0 := by unfold ScoreSlice.excess; linarith only [hl,hr]
  have hv := hs.previous
  have hu := hs.center
  have hw := ht.center
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ((k:ℝ)+1)^2*i by positivity) hh)
    (show 0 ≤ ((i:ℝ)-j)^2*T.mid*(A*((k:ℝ)+1)*S.prev+B*i*S.mid) by positivity)

end Patterns.Weighted.AxisFlow
