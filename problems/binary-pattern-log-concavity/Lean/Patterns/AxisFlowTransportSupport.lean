import Patterns.AxisFlowTransportFrame

/-!
# The exact support of the score entries after a boundary cut

Use one natural cost for the middle row. The lower row starts
two positions earlier and the upper row starts two positions later.
No subtraction of a possibly negative residual length is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def sliceStart (p s r i a : ℕ) := a+s+r+(p-2)*i

theorem raw_positive (hp : 2 ≤ p) :
    0 < Space.core p s n r i a ↔ 2*i ≤ r ∧ sliceStart p s r i a ≤ n := by
  constructor
  · intro hx
    constructor
    · by_contra! he
      exact hx.ne' (Space.over he _ _ _ _)
    by_contra! he
    exact hx.ne' (Space.core_below hp he)
  rintro ⟨hi,hn⟩
  exact Space.core_pos hp hi hn

theorem raw_lower (hp : 2 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    0 < (rawSlice p s n r i a).lo ↔ 2*i+1 ≤ r ∧ sliceStart p s r i a ≤ n+2 := by
  simp only [rawSlice,raw_positive hp]
  unfold sliceStart
  omega

theorem raw_upper (hp : 2 ≤ p) :
    0 < (rawSlice p s n r i a).hi ↔ 2*i ≤ r+1 ∧ sliceStart p s r i a+2 ≤ n := by
  simp only [rawSlice,raw_positive hp]
  unfold sliceStart
  omega

theorem raw_mid (hp : 2 ≤ p) :
    0 < (rawSlice p s n r i a).mid ↔ 2*i ≤ r ∧ sliceStart p s r i a ≤ n := raw_positive hp

theorem raw_prev (hp : 2 ≤ p) (hi : 1 ≤ i) :
    0 < (rawSlice p s n r i a).prev ↔
      2*i ≤ r+2 ∧ sliceStart p s r i a ≤ n+(p-2) := by
  simp only [rawSlice,raw_positive hp]
  unfold sliceStart
  have he : (p-2)*(i-1)+(p-2)=(p-2)*i := by rw [← Nat.mul_succ,show (i-1).succ=i by omega]
  omega

end Patterns.Weighted.AxisFlow
