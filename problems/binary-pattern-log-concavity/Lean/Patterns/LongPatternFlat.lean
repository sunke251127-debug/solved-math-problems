import Patterns.LocalUniform
import Mathlib.Algebra.Polynomial.Roots

/-!
# Ties along one column at a fixed positive weight

At large lengths the difference from any prescribed value is
rational in 1/n. If the numerator is not the zero polynomial,
a punctured neighborhood of zero excludes all of its roots.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set Filter Topology Polynomial

def specialize (z : ℝ) (f : Form) : ℝ[X] :=
  f.map (aeval z : ℚ[X] →ₐ[ℚ] ℝ).toRingHom

theorem specialize_eval (z u : ℝ) (f : Form) :
    (specialize z f).eval u = atPair z u f :=
  eval_map (aeval z : ℚ[X] →ₐ[ℚ] ℝ).toRingHom u

theorem avoid_roots (p : ℝ[X]) (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (1/(n:ℝ)) ≠ 0 := by
  classical
  let S : Set ℝ := p.roots.toFinset
  have hf : S.Finite := Finset.finite_toSet _
  have ht : (S \ {0})ᶜ ∈ 𝓝 (0:ℝ) := (hf.diff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [(show ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ∈ (S \ {0})ᶜ from tendsto_one_div_atTop_nhds_zero_nat ht),
    eventually_gt_atTop 0] with n hn hn' he
  apply hn
  exact ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),by
    change (1:ℝ)/n ≠ 0
    positivity⟩

variable {P K : ℕ} {c : Center} {z : ℝ}

def Flat (P K : ℕ) (c : Center) (z : ℝ) :=
  ∀ᶠ n in atTop, 0 < counts c z n c.k ∧ trial c z n = reference P K z

theorem flat_or_ne (P K : ℕ) (c : Center) (hz : 0 < z) :
    Flat P K c z ∨ ∀ᶠ n in atTop, trial c z n ≠ reference P K z := by
  let f := quotient c
  let p := specialize z f.top - C (reference P K z) * specialize z f.bot
  have hh : ∀ᶠ n : ℕ in atTop, 0 < counts c z n c.k ∧
      (trial c z n = reference P K z ↔ p.eval (1/(n:ℝ)) = 0) := by
    filter_upwards [(constant_weight z).eventually (supported c hz),
      (constant_weight z).eventually (f.regular (quotient_origin c hz.le))] with n hn he
    refine ⟨hn.1,?_⟩
    change atPair z (1/(n:ℝ)) f.bot ≠ 0 at he
    have hf : f.val z (1/(n:ℝ)) = trial c z n := hn.2
    rw [← hf,Fraction.val,div_eq_iff he]
    simp only [p,eval_sub,eval_mul,eval_C,specialize_eval,sub_eq_zero]
  by_cases hp : p = 0
  · left
    exact hh.mono fun n hn => ⟨hn.1,hn.2.mpr (by simp [hp])⟩
  right
  filter_upwards [hh,avoid_roots p hp] with n hn he
  exact mt hn.2.mp he

end Patterns.Weighted.LongPattern
