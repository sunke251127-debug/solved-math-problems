import Patterns.AxisFlowPivotSkew

/-!
# Variance bounds for each fixed total number of hits

The square of the hit-count difference has mean at most the total
hit count on each antidiagonal. Keeping the finite order gives the
hypergeometric version. No normalization of the coefficients is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitSkew (b : Coeffs) (i j : ℕ) := ((i:ℝ)-j)*b (i+j-1)

def hitSpread (i j : ℕ) := ((i:ℝ)-j)^2-((i:ℝ)+j)

def slotSpread (r i j : ℕ) := (r:ℝ)*hitSpread i j+2*i*(j:ℝ)

theorem hit_skew_sum (hc : Precedes f (prior g)) (ht : g N=0)
    (hb : ∀ i, 0 ≤ F i) : hitGrid N (hitDrift (hitSkew F) f g) ≤ 0 := by
  refine hit_drift_nonpos _ ?_ ?_ hc ht
  · intro i j
    unfold hitSkew
    rw [Nat.add_comm i j]
    ring
  exact fun i j h => mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (hb _)

theorem hit_spread_sum (hc : Precedes (hitMark f) (prior f)) (ht : f N=0)
    (hb : ∀ i, 0 ≤ F i) :
    hitGrid N (fun i j => F (i+j)*hitSpread i j*(f i*f j)) ≤ 0 := by
  have he : (fun i j => F (i+j)*hitSpread i j*(f i*f j)) =
      hitDrift (hitSkew F) (hitMark f) f := by
    funext i j
    simp only [hitSpread,hitDrift,hitSkew,hitMark,
      show i+(j+1)-1=i+j by omega,show j+(i+1)-1=i+j by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  exact hit_skew_sum hc ht hb

theorem HitULC.spread (hc : HitULC r f) (ht : f N=0)
    (hb : ∀ i, 0 ≤ F i) :
    hitGrid N (fun i j => F (i+j)*slotSpread r i j*(f i*f j)) ≤ 0 := by
  have he : (fun i j => F (i+j)*slotSpread r i j*(f i*f j)) =
      hitDrift (hitSkew F) (hitMark f) (hitRest r f) := by
    funext i j
    simp only [slotSpread,hitSpread,hitDrift,hitSkew,hitMark,hitRest,
      show i+(j+1)-1=i+j by omega,show j+(i+1)-1=i+j by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  exact hit_skew_sum hc (by rw [hitRest,ht,mul_zero]) hb

end Patterns.Weighted.AxisFlow
