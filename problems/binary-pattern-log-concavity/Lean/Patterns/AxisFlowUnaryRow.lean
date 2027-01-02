import Patterns.AxisFlowUnaryRate

/-!
# A direct comparison for each of the three counts

The starting offset equals the boundary indicator.
This makes the same dimer index work in all four
orientations.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_at (hp : c.p=1) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hi : c.k-1 ≤ i) (hu : i ≤ c.k+1)
    (hn : c.n+d=degreeAt c i) (hd : i+rowShift c-boundary c ≤ 2*d+6006) :
    unaryLead z (i+rowShift c-boundary c) d ≤ c.row z i ∧
    (1-1/5000)*c.row z i ≤ unaryLead z (i+rowShift c-boundary c) d := by
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  rw [← literal c hz i (i+rowShift c+d) (by omega),hp,
    show offset c=boundary c from rfl]
  unfold degreeAt at hn
  exact unary_leading hk hz ht (by omega) (by omega) (Space.boundary_le c) hd hn (by omega)

theorem unary_row (hp : c.p=1) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hi : c.k-1 ≤ i) (hu : i ≤ c.k+1)
    (hn : c.n+d=degreeAt c i) (hr : i+rowShift c-boundary c=2*d+j) (hj : j ≤ 6006) :
    (1-1/5000)*unaryTarget z c.k d j ≤ c.row z i ∧
    (1-1/5000)*c.row z i ≤ unaryTarget z c.k d j := by
  have hb := Space.boundary_le c
  have hs : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  obtain ⟨hl,ha⟩ := unary_at hp hk hz ht hi hu hn (by omega)
  obtain ⟨hm,hw⟩ := unary_target hk hz (by omega) (by omega) hr hj
  exact ⟨hm.trans hl,ha.trans hw⟩

end Patterns.Weighted.AxisFlow
