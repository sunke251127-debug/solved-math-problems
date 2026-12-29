import Patterns.AxisFlowTransportTransfer

/-!
# Length change per hit

The distance between the two starting lengths is at most the width
minus one per changed hit. Normalize its square by the shorter residual length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def forwardCost (p t : ℕ) : ℝ := 16*((p:ℝ)-1)^2/((t:ℝ)+1)^2

theorem PairFrame.length_cost (F : PairFrame p k s r w i j)
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v) :
    16*(((v:ℝ)-t)/(t+1:ℝ))^2 ≤ ((i:ℝ)-j)^2*forwardCost p t := by
  obtain ⟨hl,hu⟩ := F.distance a
  have hp := F.width
  have hj := F.lt
  have he : ((v-t:ℕ):ℝ) ≤ ((p-1:ℕ):ℝ)*((i-j:ℕ):ℝ) := by
    exact_mod_cast (show v-t ≤ (p-1)*(i-j) by omega)
  rw [Nat.cast_sub (by omega : t ≤ v),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,
    Nat.cast_sub hj.le] at he
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr
    (show (t:ℝ) ≤ v by exact_mod_cast (show t ≤ v by omega))) he 2
  rw [forwardCost,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [hh]

theorem PairFrame.length_bounds (F : PairFrame p k s r w i j)
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v) :
    t ≤ v ∧ v ≤ t+p*i := by
  obtain ⟨hl,hu⟩ := F.distance a
  have he := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le i j)
  omega

end Patterns.Weighted.AxisFlow
