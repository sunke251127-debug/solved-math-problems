import Patterns.AxisFlowPivotSpread

/-!
# Using nonpositive weighted sums in a determinant bound

The comparison is made on the ordered grid of hit indices. A signed
term may be added to the right side whenever its weighted sum is
nonpositive. Its coefficient does not enter the final determinant bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def HitCredit (N : ℕ) (g : Coeffs) (W : ℕ → ℕ → ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z →
    hitGrid N (fun i j => W i j*(weigh z g i*weigh z g j)) ≤ 0

theorem HitULC.credit (hc : HitULC r g) (ht : g N=0)
    (hb : ∀ i, 0 ≤ F i) :
    HitCredit N g (fun i j => F (i+j)*slotSpread r i j) := by
  intro z hz
  exact (hc.weighing hz).spread (by rw [weigh,ht,mul_zero]) hb

theorem HitULC.plain_credit (hc : HitULC r g)
    (hn : ∀ i, 0 ≤ g i) (ht : ∀ i, r < i → g i=0) (hu : r < N)
    (hb : ∀ i, 0 ≤ F i) :
    HitCredit N g (fun i j => F (i+j)*hitSpread i j) := by
  intro z hz
  have h₁ (i) : 0 ≤ weigh z g i := mul_nonneg (by positivity) (hn i)
  have h₂ (i) (hi : r < i) : weigh z g i=0 := by rw [weigh,ht i hi,mul_zero]
  exact hit_spread_sum ((hc.weighing hz).poisson h₁ h₂) (h₂ N hu) hb

def HitBalance (k : ℕ) (A B : ℝ) (W : ℕ → ℕ → ℝ) (F G H : Coeffs) : Prop :=
  ∀ i j, ((k:ℝ)+1)*hitMinor F G H i j ≤
    A*hitCross (prior G) G i j+(B+W i j)*(G i*G j)

theorem HitBalance.weight {W : ℕ → ℕ → ℝ}
    (h : HitBalance k A B W F G H) (hz : 0 ≤ z) (i j : ℕ) :
    ((k:ℝ)+1)*hitMinor (weigh z F) (weigh z G) (weigh z H) i j ≤
      A*z*hitCross (prior (weigh z G)) (weigh z G) i j+
      (B+W i j)*(weigh z G i*weigh z G j) := by
  rw [hit_weigh_minor,mul_assoc A z,hit_weigh_shift]
  unfold weigh
  linarith only [mul_le_mul_of_nonneg_left (h i j) (show 0 ≤ z^i*z^j by positivity)]

end Patterns.Weighted.AxisFlow
