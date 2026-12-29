import Patterns.AxisFlowTileOrder
import Patterns.StripOrder

/-!
# Length kernels at a fixed binomial degree

An unmarked row with i slots and fixed binomial degree s has
s+1−i extra free factors. Only the full unmarked row must
have a log-concave kernel. Regularity of the individual
pairs at widths two and three implies this at all weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

def SmoothPath (p : ℕ) (z : ℝ) : Prop :=
  ∀ i, Smooth (unmarked p z i)

theorem short_path (hp : p=2 ∨ p=3) (hz : 0 ≤ z) : SmoothPath p z :=
  plain_smooth (regular_pairs hp hz)

theorem bare_smooth (h : SmoothPath p m.z) (c i : ℕ) :
    Smooth (tiles (Weighted.bare m) p c i) := by
  induction c with
  | zero =>
    rw [tiled_bare]
    exact h i
  | succ c ih =>
    rw [← Dimer.extra]
    exact Or.inr (ih.right unit_kernel)

theorem bare_kernel (h : SmoothPath p m.z) (hi : i ≤ s+1) :
    Kernel (track (Weighted.bare m) p i s) := by
  have hh := bare_smooth h (s+1-i) i
  rw [expansion,Nat.sub_add_cancel hi,tiled_track] at hh
  rcases hh with he|he
  · have ht := congrFun he 0
    simp [track,parts] at ht
  exact he

theorem track_nn (m : Model Z) (p i s n : ℕ) : 0 ≤ track m p i s n := by
  rw [← tiled_track]
  exact convolve_nn (polynomial_nn _ _ _) (free_nn _) n

theorem row_nn (m : Model Z) (p s n r a : ℕ) : 0 ≤ row m p s n r a := by
  rw [← track_at]
  exact track_nn _ _ _ _ _

theorem split_track (m : Model Z) (p i s : ℕ) :
    track m p (i+1) s = track (Weighted.bare m) p (i+1) s +
      m.boundary • track (Weighted.bare m) p i s := by
  funext n
  cases n with
  | zero => simp [track]
  | succ n =>
    simpa only [track,Pi.add_apply,Pi.smul_apply,smul_eq_mul,plain,
      Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using row_decomp m p n s (i+1)

end Fibre

end Patterns.Weighted.AxisFlow
