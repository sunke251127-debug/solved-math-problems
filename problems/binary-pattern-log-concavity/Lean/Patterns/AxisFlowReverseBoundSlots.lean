import Patterns.AxisFlowReverseBoundExcess

/-!
# A single placement inequality for all row offsets

The price ratio is increasing with the score. Replace it by the
largest value permitted by the left row before expanding the
three remaining nonnegative variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace ReverseBound

def test (X D J N : ℝ) : Prop :=
  15*(X+1)*(N+1-J)*N^2 ≤ 16*(N+1)^2*(X+D+J)*(X+2*D)

set_option maxHeartbeats 1200000 in
theorem last (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    test (x+1) (y+1) z (x+1+2*(y+1)+2*z+1) := by
  rw [test,← sub_nonneg]
  ring_nf
  positivity

theorem scalar (hq : 1 ≤ X) (hd : 1 ≤ D) (hj : 0 ≤ L)
    (hn : 0 ≤ R) (he : R ≤ X+2*D+2*L+1) :
    test X D L R := by
  let U := X+2*D+2*L+1
  have ht : test X D L U := by
    simpa only [sub_add_cancel] using last (sub_nonneg.mpr hq) (sub_nonneg.mpr hd) hj
  have hu : R ≤ U := he
  have hp : 0 ≤ X+1 := by linarith only [hq]
  have hs : 0 ≤ U+1-L := by unfold U; linarith only [hq,hd,hj]
  have hh : R*(U+1) ≤ U*(R+1) := by linarith only [hu]
  have ha := hn.trans hu
  have hb := mul_le_mul
    (show R+1-L ≤ U+1-L by linarith only [hu])
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _) hs
  rw [test] at ht ⊢
  apply le_of_mul_le_mul_right _ (show 0 < (U+1)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb hp,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (R+1))]

theorem price (F : PairFrame p k s r w i j) (hr : 2*i ≤ r)
    (hq : q=r-2*i) (hd : d=i-j) (hm : m=r-i) :
    15*((q:ℝ)+2)*((k:ℝ)+2-j)*((k:ℝ)+1)^2 ≤
      16*((k:ℝ)+2)^2*((m:ℝ)+1)*(q+1+2*d) := by
  have hl := F.left
  have hj := F.lt
  have hz := scalar (by simp : (1:ℝ) ≤ (q:ℝ)+1)
    (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
    (Nat.cast_nonneg (α:=ℝ) j) (by positivity : 0 ≤ (k:ℝ)+1)
    (by exact_mod_cast (show k+1 ≤ q+1+2*d+2*j+1 by omega))
  have hy : (q:ℝ)+1+d+j=m+1 := by exact_mod_cast (show q+1+d+j=m+1 by omega)
  rw [test,hy,show (q:ℝ)+1+1=q+2 by ring,show (k:ℝ)+1+1=k+2 by ring] at hz
  exact hz

end ReverseBound

end Patterns.Weighted.AxisFlow
