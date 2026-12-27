import Patterns.AxisFlowBaselineBand

/-!
# Separating the two parities of the single-step fraction

The decreasing map for successive fractions has a
fixed point in (0,1/25] at high activity. Every even
index is above this point and every odd one below.
The fraction at index i adds the (i+1)-st slot.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem lead_rule (m : Model Z) (i : ℕ) :
    (1+(m.z/m.p^2)*lead m i)*lead m (i+1) = 1 := by
  have hp := zero_lt_one.trans_le m.hp
  have h₀ := mass_pos m i
  have h₁ := mass_pos m (i+1)
  have h₂ := mass_pos m (i+2)
  rw [lead,lead]
  field_simp
  <;> rw [mass.eq_3 m i]
  <;> ring

theorem lead_start (m : Model Z) (hb : m.boundary ≤ 1) : 1/2 ≤ lead m 0 := by
  have hp := m.hp
  rw [lead,le_div_iff₀ (mass_pos m _),mass.eq_1,mass.eq_2]
  linarith

theorem small_fixed (hx : 700 ≤ x) :
    ∃ v, 0 < v ∧ v ≤ 1/25 ∧ (1+x*v)*v = 1 := by
  have hh : Continuous (fun b : ℝ => (1+x*b)*b) := by fun_prop
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/25)
    hh.continuousOn (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by change 1 ≤ (1+x*(1/25))*(1/25); linarith⟩)
  exact ⟨v,hv.1.lt_of_ne (fun h => by subst v; norm_num at he),hv.2,he⟩

theorem lead_split (m : Model Z) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (hv : 0 < v) (hu : v ≤ 1/25) (he : (1+(m.z/m.p^2)*v)*v = 1) (i : ℕ) :
    (i%2=0 → v ≤ lead m i) ∧ (i%2=1 → lead m i ≤ v) := by
  have ht : 0 ≤ m.z/m.p^2 := by linarith
  induction i with
  | zero =>
    exact ⟨fun _ => hu.trans ((by norm_num : (1:ℝ)/25 ≤ 1/2).trans (lead_start m hb)),
      fun h => by omega⟩
  | succ i ih =>
    have hh := lead_rule m i
    have hp := lead_pos m i
    have hh' : 0 < 1+(m.z/m.p^2)*lead m i := by positivity
    constructor
    · intro h
      apply le_of_mul_le_mul_left _ hh'
      rw [hh]
      exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (ih.2 (by omega)) ht)) hv.le).trans he.le
    intro h
    apply le_of_mul_le_mul_left _ hh'
    rw [hh]
    exact he.ge.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ih.1 (by omega)) ht)) hv.le)

theorem lead_odd_small (m : Model Z) (hb : m.boundary ≤ 1) (hx : 700 ≤ m.z/m.p^2)
    (hi : i%2=1) : lead m i ≤ 1/25 := by
  obtain ⟨v,hv,hu,he⟩ := small_fixed hx
  exact ((lead_split m hb hx hv hu he i).2 hi).trans hu

end Patterns.Weighted.AxisFlow
