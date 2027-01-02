import Patterns.AxisFlowGeoEval

/-!
# Reading both cost moments from the differentiated mass

Uniqueness of the derivative first identifies the
total cost. Differentiate that equality on the open
interval to identify the centered second moment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Set Filter Topology

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

variable {C : OffsetSum}

theorem GeoLaw.first_moment (h : GeoLaw (momentAt C 0) E V) (hq : 0 < q) (hu : q < 1)
    (hd : Differentiates C q) :
    momentAt C 1 q = E q*momentAt C 0 q := by
  exact (div_left_inj' hq.ne').mp ((hd 0).unique (h.first hq hu))

theorem GeoLaw.second_moment (h : GeoLaw (momentAt C 0) E V) (hq : 0 < q) (hu : q < 1)
    (hd : ∀ t : ℝ, 0 < t → Differentiates C t) :
    momentAt C 2 q = (V q+E q^2)*momentAt C 0 q := by
  have hh : momentAt C 1 =ᶠ[𝓝 q] fun t => E t*momentAt C 0 t := by
    filter_upwards [Ioo_mem_nhds hq hu] with t ht
    exact h.first_moment ht.1 ht.2 (hd t ht.1)
  have ht := ((h.second hq hu).mul (h.first hq hu)).congr_of_eventuallyEq hh
  have he := (hd q hq 1).unique ht
  change momentAt C 2 q/q = V q/q*momentAt C 0 q+E q*(E q*momentAt C 0 q/q) at he
  field_simp at he
  linarith only [he]

theorem residual_expand (C : OffsetSum) (q M : ℝ) (n : ℕ) :
    C (geometric q * residual n M) =
      momentAt C 2 q-2*((n:ℝ)+1/2-M)*momentAt C 1 q+
        ((n:ℝ)+1/2-M)^2*momentAt C 0 q := by
  let f (k : ℕ) : ℕ → ℝ := fun a => momentTerm k a q
  have hh : geometric q*residual n M =
      f 2-(2*((n:ℝ)+1/2-M)) • f 1+((n:ℝ)+1/2-M)^2 • f 0 := by
    funext a
    simp only [f,momentTerm,geometric,Pi.mul_apply,residual,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  simp only [hh,map_add,map_sub,map_smul,smul_eq_mul,momentAt,f]

theorem GeoLaw.centered (h : GeoLaw (momentAt C 0) E V) (hq : 0 < q) (hu : q < 1)
    (hd : ∀ t : ℝ, 0 < t → Differentiates C t) (he : E q + M = (n:ℝ)+1/2) :
    C (geometric q*residual n M) = V q*C (geometric q) := by
  rw [residual_expand,h.second_moment hq hu hd,h.first_moment hq hu (hd q hq),
    ← he,moment_zero]
  ring

end Patterns.Weighted.AxisFlow
