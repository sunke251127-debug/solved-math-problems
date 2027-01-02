import Patterns.ExcessReverse

/-!
# Leading coefficients at fixed excess

The top degrees of the boundary profile and the plain profile
differ by one. Their leading coefficient limits differ by a
factor two, which cancels from the three-step comparison.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ}

def degree (e : Bool) (m : ℕ) := if e then m+1 else m

def lead (e : Bool) (m : ℕ) := if e then 2*unitMass m else unitMass m

theorem lead_pos (e : Bool) (m : ℕ) : 0 < lead e m := by
  cases e
  · exact unit_pos m
  exact mul_pos (by norm_num) (unit_pos m)

theorem high_profile (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop atTop) (e : Bool) (m : ℕ) :
    Tendsto (fun i => profile e (k i:ℝ)⁻¹ (x i) (r i) (s i) m / x i^(degree e m))
      atTop (𝓝 (lead e m)) := by
  cases e
  · exact high_normal hk hr hs hx m
  have hh := (high_front hk hr hs hx m).add ((tendsto_const_nhds (x:=(2:ℝ))).mul
    (high_normal hk (hr.sub 1) hs hx m))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  simp only [degree,profile,if_true,pow_succ]
  field_simp

def trip (m : ℕ) := ((m:ℝ)+1)*(m+2)*(m+3)

theorem trip_mass (m : ℕ) : unitMass m = trip m * unitMass (m+3) := by
  have h := lower_mass (m+3) 3 (by omega)
  rw [show m+3-3=m by omega] at h
  rw [h]
  simp only [falling,trip]
  push_cast
  ring

theorem step_strict (m : ℕ) : unitMass (m+3+3) * unitMass m < unitMass (m+3)^2 := by
  have hh : trip m < trip (m+3) := by
    unfold trip
    push_cast
    linarith only [show 0 < 9*(m:ℝ)^2+63*m+114 by positivity]
  have he := mul_lt_mul_of_pos_right hh (mul_pos (unit_pos (m+3+3)) (unit_pos (m+3)))
  calc
    _ = trip m * (unitMass (m+3+3)*unitMass (m+3)) := by rw [trip_mass m]; ring
    _ < _ := he
    _ = _ := by rw [← mul_assoc,← trip_mass,sq]

theorem lead_compare (e : Bool) {m : ℕ} (hm : 3 ≤ m) :
    lead e (m+3) * lead e (m-3) < lead e m ^ 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+3 := ⟨m-3,by omega⟩
  rw [Nat.add_sub_cancel]
  cases e
  · exact step_strict j
  simp only [lead,if_true]
  linarith only [step_strict j]

end Patterns.Weighted.Excess
