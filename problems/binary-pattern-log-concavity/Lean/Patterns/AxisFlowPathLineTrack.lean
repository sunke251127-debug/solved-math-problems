import Patterns.AxisFlowPathLineBatch

/-!
# The total price of a length comparison

The remaining free parts cost one each. A uniform bound on all the tracks gives the Newton estimate at the required degree.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem Table.all (h : Table p z e b) (i : ℕ) :
    Budget (cost e i+b) (unmarked p z i) := by
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with he|he
  · rw [he]; exact h.even _
  rw [he]; exact h.odd _

theorem Table.smooth (h : Table p z e b) : Fibre.SmoothPath p z :=
  fun i => (h.all i).1

theorem Table.tiles (h : Table p m.z e b) (l i : ℕ) :
    Condition (l+(cost e i+b)) (Dimer.tiles (Weighted.bare m) p l i) := by
  induction l with
  | zero =>
    rw [tiled_bare,zero_add]
    exact (h.all i).2
  | succ l ih =>
    rw [← Dimer.extra,show l+1+(cost e i+b)=1+(l+(cost e i+b)) by omega]
    exact prepend unit_kernel free_condition (Fibre.bare_smooth h.smooth _ _) ih

def price (heavy : Bool) (b k s : ℕ) := s+b+if heavy then k else 0

theorem Table.budget (h : Table p m.z e b) (k s : ℕ) :
    TrackBudget m p k s (price e b k s) := by
  refine ⟨h.smooth,?_⟩
  intro i hi hik hpos _
  have ht := h.tiles (s-i) i
  have hu : s-i+(cost e i+b) ≤ price e b k s := by
    cases e <;> simp only [cost,price,if_true,Bool.false_eq_true,if_false] <;> omega
  have hv := ht.increase (Fibre.bare_smooth h.smooth _ _) hu
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track,Nat.sub_add_cancel hpos] at hv
  exact hv

end PathLine

end Patterns.Weighted.AxisFlow
