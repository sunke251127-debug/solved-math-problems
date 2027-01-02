import Patterns.AxisFlowTipError

/-!
# The third odd comparison at widths four and five

Both diagonal estimates apply throughout this small range
of weights. The choice of degree depends on the boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer RowNewton WideRow

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z} {bnd : Bool}

namespace Third

theorem wide_entry (hp : p=4 ∨ p=5) (hk : 4 ≤ k)
    (hz : 1 < m.z) (hw : m.z ≤ 3/2) (he : m.boundary=(bnd.toNat:ℝ))
    (hb : bnd=true → s ≤ k) (hr : k ≤ r) (hrk : r ≤ k+1) (hl : r ≤ s+1)
    (hs : s ≤ k+1) (hn : r-1+s ≤ n) (hu : 0 < entryAt m p n r s) :
    target m.z < ((k:ℝ)+1)*(1-
      entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)/entryAt m p n r s^2) := by
  have ht : TrackBudget m p k s (costAt p k bnd) := by
    rcases hp with rfl|rfl
    · exact budget_four (four_certified m.hz (by linarith)) hk hb
    exact budget_five (rate_two le_rfl m.hz (by linarith)) hb
  have h₁ : costAt p k bnd ≤ 2*k+1 := by unfold costAt; omega
  have h₂ : 9*((k:ℝ)+1) ≤ 7*((costAt p k bnd:ℝ)+1) := by
    have h : bnd.toNat ≤ 1 := by cases bnd <;> decide
    exact_mod_cast (show 9*(k+1) ≤ 7*(costAt p k bnd+1) by unfold costAt; omega)
  exact priced_gain hz h₁ h₂ hu
    (ht.diagonal (by omega) hs hrk (by omega) (by omega) hl hn hu)
    (price_error ht.smooth hp hz.le he hk hr hl)

end Third

end Patterns.Weighted.AxisFlow
