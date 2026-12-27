import Patterns.AxisPressureTotal
import Patterns.DensityDominant

/-!
# A geometric solution at each positive radius

At the reciprocal of the density base the positive root
balances the two sums. The comparison solutions have no
polynomial prefactor in the word length.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Finset

variable {p n : ℕ} {x z : ℝ}

def Evolves (p : ℕ) (z t : ℝ) (F H : ℕ → ℝ) : Prop :=
  ∀ n, p ≤ n →
    F (n+1) = F n + t * ((∑ i ∈ range p, F (n-(i+1))) + z * (t * H (n-p))) ∧
    H (n+1) = H n + F n

def price (p : ℕ) (z x : ℝ) := (base p z x)⁻¹

def solution (c x : ℝ) (n : ℕ) := c / x^n

theorem evolves {Z : ℝ} (m : Model Z) (p : ℕ) (t : ℝ) :
    Evolves p m.z t (total m p t) (extra m p t) :=
  fun n h => ⟨total_next m h t,extra_next m p n t⟩

theorem price_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < price p z x :=
  inv_pos.mpr (base_pos hp hx h hz)

theorem balance (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    1/x = 1 + price p z x *
      (words p x + z * (price p z x * (geom x * x^p))) := by
  have hr := root_pos hp hx h hz
  have hg := geom_pos hx h
  calc
    _ = 1 + 1/geom x := by unfold geom; field_simp <;> ring
    _ = 1 + (words p x * root p z x + z*x^p)/(geom x * root p z x^2) := by
      rw [← characteristic p hx hz]
      field_simp
    _ = _ := by unfold price base; field_simp <;> ring

theorem shift_solution {d : ℕ} (hd : d ≤ n) (hx : 0 < x) (c : ℝ) :
    solution c x (n-d) = solution c x n * x^d := by
  rw [solution,solution,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,← pow_add,Nat.add_sub_of_le hd]

theorem sum_solution (hn : p ≤ n) (hx : 0 < x) (h : x < 1) (c : ℝ) :
    (∑ i ∈ range p, solution c x (n-(i+1))) = solution c x n * words p x := by
  calc
    _ = ∑ i ∈ range p, solution c x n * x * x^i := by
      apply sum_congr rfl
      intro i hi
      rw [shift_solution (show i+1 ≤ n from (mem_range.mp hi).trans_le hn) hx,pow_succ]
      ring
    _ = _ := by
      rw [← mul_sum,geom_sum_eq h.ne,words,show x-1=-(1-x) by ring,div_neg]
      ring

end Patterns.Weighted.AxisPressure
