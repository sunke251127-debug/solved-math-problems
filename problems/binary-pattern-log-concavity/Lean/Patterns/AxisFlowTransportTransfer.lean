import Patterns.AxisFlowTransportPrevious

/-!
# Transfer of rate bounds through the multiplicities

The cross products inherit any nonnegative upper factor for the lower-score rates.
The remaining factor is a comparison of the fractions of unused slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem transfer_factor (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hl : A*L=C*X) (hr : B*R=D*Y) (he : C*B ≤ y*(D*A)) :
    L*Y ≤ y*(R*X) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [congrArg (fun u : ℝ => u*B*Y) hl,
    congrArg (fun u : ℝ => y*u*A*X) hr,mul_le_mul_of_nonneg_right he (mul_nonneg hx hy)]

theorem PairFrame.fraction (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    ((r-2*i:ℕ):ℝ)*((w-j:ℕ):ℝ) ≤ ((w-2*j:ℕ):ℝ)*((r-i:ℕ):ℝ) := by
  have hj := F.lt
  have hh := F.near
  have hq : r-2*i ≤ w-2*j := by omega
  have he : ((r-2*i:ℕ):ℝ)*j ≤ ((w-2*j:ℕ):ℝ)*i := by
    exact_mod_cast Nat.mul_le_mul hq hj.le
  rw [show w-j=w-2*j+j by omega,show r-i=r-2*i+i by omega,Nat.cast_add,Nat.cast_add]
  linarith only [he]

theorem PairFrame.lower_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v)
    (hy : 0 ≤ y) (he : scoreRate p (s-1) (r-2*i-1) t ≤ y*scoreRate p (s-1) (w-2*j-1) v) :
    (rawSlice p s n r i a).lo*(rawSlice p s n w j a).mid ≤
      y*((rawSlice p s n w j a).lo*(rawSlice p s n r i a).mid) := by
  obtain ⟨hp,hs,_⟩ := F.ranges
  obtain ⟨hx,hz⟩ := F.raw a n
  have hj := F.lt
  have hh := F.near
  have hw : 2*j+1 ≤ w := by omega
  have ha : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hb : 0 < ((w-j:ℕ):ℝ) := by exact_mod_cast (show 0 < w-j by omega)
  refine transfer_factor ha hb hx.center hz.center (raw_lo_rate hp hs hr ht)
    (raw_lo_rate hp hs hw hv) ?_
  have hm := mul_le_mul (F.fraction (by omega)) he (score_rate_pos (by omega : 1 ≤ p)
    (s-1) (r-2*i-1) t).le (by positivity)
  linarith only [hm]

end Patterns.Weighted.AxisFlow
