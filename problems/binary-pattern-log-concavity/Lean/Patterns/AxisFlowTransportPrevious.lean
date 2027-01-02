import Patterns.AxisFlowTransportAdjacent

/-!
# The upper neighbor and the preceding hit

Inside the support the upper neighbor uses the reciprocal rate.
The preceding hit adds two bounded parts and restores the length spent on the last hit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem raw_hi_rate (hp : 2 ≤ p) (hi : 2*i ≤ r)
    (hn : n = sliceStart p s r i a + (t+2)) :
    (((r-2*i:ℕ):ℝ)+1)*scoreRate p s (r-2*i) t*(rawSlice p s n r i a).hi =
      (((r-i:ℕ):ℝ)+1)*(rawSlice p s n r i a).mid := by
  have he := score_rate_mul (show 1 ≤ p by omega) s (r-2*i) t
  rw [raw_hi_at hp (by omega : 2*i ≤ r+1) (by omega : n=sliceStart p s r i a+2+t),
    raw_mid_at hp hi hn,
    show r+1-2*i=r-2*i+1 by omega,← mul_assoc _ _ (boxes p s _ _),← choose_ahead hi,← he]
  ring

def prevRate (p s q t : ℕ) : ℝ := boxes p s (q+2) (t+(p-2))/boxes p s q t

theorem prev_rate_mul (hp : 1 ≤ p) (s q t : ℕ) :
    prevRate p s q t*boxes p s q t = boxes p s (q+2) (t+(p-2)) := by
  rw [prevRate,div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne']

theorem raw_prev_rate (hp : 2 ≤ p) (hi : 1 ≤ i) (hr : 2*i ≤ r)
    (hn : n = sliceStart p s r i a + t) :
    (((r-2*i:ℕ):ℝ)+1)*(((r-2*i:ℕ):ℝ)+2)*(rawSlice p s n r i a).prev =
      (((r-i:ℕ):ℝ)+1)*i*prevRate p s (r-2*i) t*(rawSlice p s n r i a).mid := by
  have hh := hit_choose_left (q:=r-2*i) (n:=r-i) hi (by omega)
  have he := prev_rate_mul (show 1 ≤ p by omega) s (r-2*i) t
  rw [raw_prev_at hp hi (by omega : 2*i ≤ r+1)
      (by omega : n+(p-2)=sliceStart p s r i a+(t+(p-2))),
    raw_mid_at hp hr hn,
    show r+2-2*i=r-2*i+2 by omega,← he]
  linarith only [congrArg (fun x : ℝ => x*prevRate p s (r-2*i) t*boxes p s (r-2*i) t) hh]

end Patterns.Weighted.AxisFlow
