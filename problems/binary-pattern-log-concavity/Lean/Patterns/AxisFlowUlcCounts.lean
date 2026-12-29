import Patterns.AxisFlowUlcCombine
import Patterns.AxisFlowStairFraction

/-!
# Reading the hit coefficients at their natural offsets

The residual length t starts at s + r + (p−2)i. The unmarked
count uses all q gates. At the other boundary the same count is
translated once and the marked count uses q−1 gates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitLine (p b s n r i : ℕ) : ℝ := Space.term p b s n r i b

def hitPiece (p b s q m t : ℕ) : ℝ :=
  if b = 0 then boxes p s q t else
  if q = 0 then prior (boxes p s 0) t else hitBlend p s (q-1) (markRate q m) t

theorem line_nn (p b s n r i : ℕ) : 0 ≤ hitLine p b s n r i := Space.term_nn _ _ _ _ _ _ _

theorem line_support (hp : 2 ≤ p) (hb : b ≤ 1) :
    0 < hitLine p b s n r i ↔
      2*i ≤ r ∧ s+r+(p-2)*i+(if 2*i=r then b else 0) ≤ n :=
  Space.support hp hb

theorem hit_core_count (hp : 2 ≤ p) (hi : 2*i ≤ r)
    (hn : n=b+s+r+(p-2)*i+t) :
    Space.core p s n r i b = ((r-i).choose i:ℝ)*boxes p s (r-2*i) t := by
  apply core_boxes
  rw [Space.cost hp hi,hn]

theorem hit_core_prior (hp : 2 ≤ p) (hi : 2*i ≤ r)
    (hn : n=s+r+(p-2)*i+t) :
    Space.core p s n r i 1 = ((r-i).choose i:ℝ)*prior (boxes p s (r-2*i)) t := by
  cases t with
  | zero =>
    rw [prior,mul_zero]
    exact Space.core_below hp (by omega)
  | succ t =>
    rw [prior]
    exact hit_core_count hp hi (by omega)

theorem hit_plain_count (hp : 2 ≤ p) (hi : 2*i ≤ r)
    (hn : n=s+r+(p-2)*i+t) :
    hitLine p 0 s n r i = ((r-i).choose i:ℝ)*boxes p s (r-2*i) t := by
  have he : hitLine p 0 s n r i = Space.core p s n r i 0 := by
    cases r <;> simp [hitLine,Space.term]
  rw [he]
  exact hit_core_count hp hi (by omega)

end Patterns.Weighted.AxisFlow
