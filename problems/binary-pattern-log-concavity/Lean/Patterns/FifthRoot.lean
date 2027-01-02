import Patterns.AxisFailure

/-!
# The septic obstruction for extra patterns of length four

Direction IV at score five has a unique long-word root. Its polynomial
and its rational enclosure are checked from the general coefficient.
FifthEndpoint treats the finite column.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
open Axis Eventual Family Filter

def septic (z : ℝ) : ℝ :=
  9*z^7 - 120*z^6 - 5328*z^5 - 37376*z^4 - 123392*z^3 -
    215040*z^2 - 188416*z - 65536

def denominator (z : ℝ) : ℝ :=
  (z+4)*(3*z+4)*(z^2+12*z+16)*(z^3+24*z^2+80*z+64)

variable {z t : ℝ}

theorem denominator_pos (hz : 0 ≤ z) : 0 < denominator z := by
  unfold denominator
  positivity

set_option maxHeartbeats 1200000 in
theorem coefficient (hz : 0 ≤ z) :
    firstCoeff 2 5 z * denominator z = -septic z := by
  let w := shortest 2 (by decide) z hz
  have eq : bend w 5 = firstCoeff 2 5 z := bend_eq w rfl rfl rfl rfl (by decide)
  have hp : w.model.p = 2 := by norm_num [w,shortest,Family.model]
  have hb : w.model.boundary = 0 := rfl
  have hw : w.model.z = z := rfl
  rw [← eq, bend_formula w rfl rfl 4]
  norm_num [x,disc,mass,hp,hb,hw]
  unfold denominator septic
  field_simp
  ring

theorem positive_iff (hz : 0 ≤ z) : 0 < septic z ↔ firstCoeff 2 5 z < 0 := by
  have h := coefficient hz
  constructor
  · intro hs
    exact lt_of_not_ge fun hc => hs.not_ge (by
      linarith only [h, mul_nonneg hc (denominator_pos hz).le])
  · intro hc
    linarith only [h, mul_neg_of_neg_of_pos hc (denominator_pos hz)]

theorem zero_iff (hz : 0 ≤ z) : septic z = 0 ↔ firstCoeff 2 5 z = 0 := by
  rw [← neg_eq_zero, ← coefficient hz, mul_eq_zero, or_iff_left (denominator_pos hz).ne']

theorem root : ∃! t : ℝ, 0 < t ∧ septic t = 0 := by
  obtain ⟨t,⟨ht,he⟩,hu⟩ := (root_iff (P:=2) (j:=5) (by decide) (by decide)).mpr (by decide)
  exact ⟨t, ⟨ht,(zero_iff ht.le).mpr he⟩,
    fun v hv => hu v ⟨hv.1,(zero_iff hv.1.le).mp hv.2⟩⟩

theorem range_iff (ht : 0 < t) (he : septic t = 0) (hz : 0 ≤ z) :
    septic z ≤ 0 ↔ z ≤ t := by
  rw [← not_lt, positive_iff hz,
    (coeff_sign (by decide) (by decide) ht ((zero_iff ht.le).mp he) hz).2, not_lt]

theorem enclosure (ht : 0 < t) (he : septic t = 0) :
    3440365248857920037/10^17 < t ∧ t < 3440365248857920038/10^17 := by
  have hl : septic (3440365248857920037/10^17) < 0 := by norm_num [septic]
  have hr : 0 < septic (3440365248857920038/10^17) := by norm_num [septic]
  refine ⟨((range_iff ht he (by norm_num)).mp hl.le).lt_of_ne ?_, ?_⟩
  · exact fun h => hl.ne (h.symm ▸ he)
  · exact lt_of_not_ge fun h => hr.not_ge ((range_iff ht he (by norm_num)).mpr h)

theorem upper (hz : 0 ≤ z) (h : septic z ≤ 0) : z ≤ 35 := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  linarith only [(range_iff ht he hz).mp h, (enclosure ht he).2]

theorem failure (hz : 0 ≤ z) {K : ℕ} (hk : K = 4 ∨ K = 5) (h : 0 < septic z) :
    z ∉ valid 2 K := by
  intro hv
  have hc := valid_nonneg (by decide) (by omega) hv
  rw [show firstOddAtLeast K = 5 by rcases hk with rfl|rfl <;> decide] at hc
  exact ((positive_iff hz).mp h).not_ge hc

end Patterns.Weighted.Fifth
