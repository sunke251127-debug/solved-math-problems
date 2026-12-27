import Patterns.SpaceSign

/-!
# A terminating test for each literal center, with a height bound

The denominator checks support, including the exceptional patterns of
length three. The two comparison polynomials use both branches of D.
The same height bound works even if leading coefficients cancel.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint FiniteAxis.IntPoly Filter

variable {P K : ℕ} {z : ℝ} {c : Center}

def cutoff (P K : ℕ) (c : Center) : ℕ :=
  let q := encode c
  max (height q.den) (max (height (flat K q)) (height (odd P (firstOddAtLeast K) q)))

def lateTest (P K : ℕ) (c : Center) : Bool :=
  let q := encode c
  decide (0 < lead q.den ∧ 0 < lead (flat K q) ∧
    0 < lead (odd P (firstOddAtLeast K) q))

theorem late_iff (hp : 1 ≤ P) (hz : (cutoff P K c : ℝ) ≤ z) :
    fails P K c z ↔ c.fits P K ∧ lateTest P K c = true := by
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  simp only [cutoff,Nat.cast_max,max_le_iff] at hz
  have hd : 0 < lead (encode c).den ↔ 0 < c.row z c.k := by
    rw [sign_iff _ hz.1,den_value hz']
    exact ⟨fun h => (c.row_nonneg _ hz').lt_of_ne fun e => by rw [← e] at h; simp at h,
      fun h => sq_pos_of_pos h⟩
  simp only [lateTest,decide_eq_true_eq,hd,sign_iff _ hz.2.1,sign_iff _ hz.2.2]
  exact ⟨fun h => ⟨h.1,h.2.1,(compare_iff hp hz' h.2.1 K).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(compare_iff hp hz' h.2.1 K).mpr h.2.2⟩⟩

theorem late (hp : 1 ≤ P) (K : ℕ) (c : Center) :
    ∀ᶠ z : ℝ in atTop, fails P K c z ↔ c.fits P K ∧ lateTest P K c = true :=
  (eventually_ge_atTop (cutoff P K c:ℝ)).mono fun _ hz => late_iff hp hz

theorem permanent (hp : 1 ≤ P) :
    (∃ᶠ z : ℝ in atTop, fails P K c z) ↔ c.fits P K ∧ lateTest P K c = true := by
  constructor
  · intro h
    obtain ⟨_,hf,he⟩ := (h.and_eventually (late hp K c)).exists
    exact he.mp hf
  exact fun h => ((late hp K c).mono fun _ he => he.mpr h).frequently

end Patterns.Weighted.Space
