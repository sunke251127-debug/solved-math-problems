import Patterns.FifthRows

/-!
# Reversing the length polynomial near an infinite root

The highest two coefficients become the constant and linear
terms in 1/x. The remaining polynomial is continuous at 1/x = 0.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
open Set Filter Topology

namespace Horner

variable {x u : ℝ}

theorem append (s : List Row) (a : Row) (x u : ℝ) :
    sum (s ++ [a]) x u = sum s x u + x^s.length * eval a u := by
  induction s with
  | nil => simp [sum]
  | cons b s ih =>
    rw [List.cons_append,sum,ih,sum,List.length_cons,pow_succ]
    ring

theorem reverse (s : List Row) (hx : 0 < x) (u : ℝ) :
    sum s x u * (1/x)^s.length = (1/x) * sum s.reverse (1/x) u := by
  induction s with
  | nil => simp [sum]
  | cons a s ih =>
    rw [sum,List.length_cons,pow_succ,List.reverse_cons,append,List.length_reverse]
    have he : x * (1/x) = 1 := by field_simp
    linear_combination ih + sum s x u * (1/x)^s.length * he

theorem joint {α : Type*} {l : Filter α} {f g : α → ℝ}
    (s : List Row) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 u)) :
    Tendsto (fun i => sum s (f i) (g i)) l (𝓝 (sum s x u)) := by
  induction s with
  | nil => exact tendsto_const_nhds
  | cons a s ih =>
    have he : Continuous (eval a) := by unfold eval; fun_prop
    exact (he.continuousAt.tendsto.comp hg).add (hf.mul ih)

end Horner

namespace Steps
open Horner

def rest : List Row := rows.reverse.tail.tail

theorem reverse_zero {x u : ℝ} (hx : 0 < x) (he : R x u = 0) :
    eval r22 u + 1/x * (eval r21 u + 1/x * sum rest (1/x) u) = 0 := by
  have h := (reverse rows hx u).symm
  rw [show sum rows x u = 0 from he,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem rest_zero (u : ℝ) : sum rest 0 u = eval r20 u := by
  change eval r20 u + 0 * sum rest.tail 0 u = _
  ring

end Steps
end Patterns.Weighted.Fifth
