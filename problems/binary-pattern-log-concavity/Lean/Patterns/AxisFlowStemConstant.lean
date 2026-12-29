import Patterns.AxisFlowTipOuter

/-!
# Newton certificates from negative real roots

For a real polynomial positive on the nonnegative axis, a
nonconstant factor with only real roots can be divided by a
monic linear factor with positive constant term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem constant_good (hz : 0 < z) : Four.Good 0 (C z) := by
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · intro i
    rw [coeff_C]
    split <;> positivity
  · intro i j k hij hjk _ hk
    rw [coeff_C] at hk ⊢
    split_ifs at * <;> first | exact hz | omega
  · intro i hi
    rw [coeff_C] at hi
    split at hi
    · subst i; simp
    · exact (lt_irrefl _ hi).elim
  · intro i _ h
    simp at h

theorem negative_root {f : ℝ[X]} (hn : f.natDegree ≠ 0)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < eval x f)
    (hr : ∀ w : ℂ, aeval w f=0 → w.im=0) :
    ∃ x : ℝ, x < 0 ∧ X-C x ∣ f := by
  have hd : f.degree ≠ 0 := by
    intro h
    exact hn (by rw [natDegree,h]; rfl)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f hd
  have he : w = algebraMap ℝ ℂ w.re := by
    apply Complex.ext
    · simp
    · simp [hr w hw]
  have hh : eval w.re f=0 := by
    have ha : aeval (algebraMap ℝ ℂ w.re) f=0 := he ▸ hw
    rw [aeval_algebraMap_apply_eq_algebraMap_eval] at ha
    exact (algebraMap ℝ ℂ).injective (ha.trans (map_zero _).symm)
  refine ⟨w.re,lt_of_not_ge (fun h => (hp _ h).ne' hh),dvd_iff_isRoot.mpr hh⟩

end Stem

end Patterns.Weighted.AxisFlow
