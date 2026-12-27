import Patterns.AxisFlowEdgeMass
import Patterns.AxisFlowLeadOdd

/-!
# An upper bound on the increase in the boundary fraction

The change in edge probability is no larger than
the positive change in the corresponding single-step
fraction divided by the actual width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem edge_link (m : Model Z) (i : ℕ) :
    (m.p+m.boundary*lead (bare m) i)*edgeShare m i =
      m.boundary*lead (bare m) i := by
  apply mul_right_cancel₀ (mass_pos m (i+1)).ne'
  rw [mul_assoc,edge_mul,bare_mass]
  have hh : lead (bare m) i*mass (bare m) (i+1) = m.p*mass (bare m) i :=
    lead_mul (bare m) i
  linarith only [congrArg (m.boundary * ·) hh]

theorem edge_bounds (m : Model Z) (hb : m.boundary ≤ 1) (hp : 4 ≤ m.p) (i : ℕ) :
    0 ≤ edgeShare m i ∧ edgeShare m i ≤ 1/4 := by
  have hx : 0 ≤ edgeShare m i :=
    div_nonneg (mul_nonneg m.hb (mass_pos _ _).le) (mass_pos _ _).le
  have hu := mul_le_mul hb (lead_le (bare m) i) (lead_pos _ _).le zero_le_one
  refine ⟨hx,?_⟩
  linarith only [edge_link m i,hu,mul_le_mul_of_nonneg_right hp hx,
    mul_nonneg (mul_nonneg m.hb (lead_pos (bare m) i).le) hx]

theorem edge_change (m : Model Z) (hb : m.boundary ≤ 1) (hp : 4 ≤ m.p)
    (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2) :
    700*m.p*(edgeShare m (i+2)-edgeShare m i) ≤ premium (bare m) (i+2) := by
  have ht := premium_nn (bare m) rfl (i+2)
  have hl := lead_change (bare m) rfl hi hx
  have he := (edge_bounds m hb hp i)
  have hh : m.boundary*(1-edgeShare m i) ≤ 1 :=
    (mul_le_of_le_one_right m.hb (sub_le_self _ he.1)).trans hb
  have hf : 0 ≤ m.boundary*(1-edgeShare m i) := mul_nonneg m.hb (by linarith only [he.2])
  rcases le_or_gt (edgeShare m (i+2)) (edgeShare m i) with hu|hu
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hu)).trans ht
  have hv := mul_nonneg (mul_nonneg m.hb (lead_pos (bare m) (i+2)).le)
    (sub_nonneg.mpr hu.le)
  have hm := (mul_le_mul_of_nonneg_right hl hf).trans (mul_le_of_le_one_right ht hh)
  linarith only [hm,hv,edge_link m (i+2),edge_link m i]

end Patterns.Weighted.AxisFlow
