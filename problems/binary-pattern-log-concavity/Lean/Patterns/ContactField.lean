import Patterns.ContactFinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Exact arithmetic of an attained optimum and of the reference

At any weight where either the reference is sharp or a finite
minimum is attained, the true optimum belongs to the field generated
by the weight. A finite column cover at this one weight suffices to
obtain the premise. The field statement also retains the infimum
assertion, including when the optimum is negative.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Polynomial IntermediateField

variable {P K : ℕ} {z y : ℝ} {s : Set Center}

def Decided (P K : ℕ) (z : ℝ) := z ∈ valid P K ∨ ∃ c, optimizer P K c z

theorem covers.decided (h : covers P K s z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    Decided P K z := or_iff_not_imp_left.mpr fun hx => h.attained hp hk hz hx hs hf

theorem Decided.formula (h : Decided P K z) :
    ∃ f : Law, 0 < aeval z f.den ∧ IsGLB (values P K z) (f.value z) := by
  rcases h with hv|⟨c,_,hi,hl⟩
  · rcases le_total (scale 1 K) (Low.oddGap (firstOddAtLeast K) (z/(P:ℝ)^2)) with he|he
    · refine ⟨flatLaw K,flat_den _ _,?_⟩
      rw [flat_value,← min_eq_left he]
      exact hv.2
    · refine ⟨oddLaw P (firstOddAtLeast K),odd_den P _ hv.1,?_⟩
      rw [odd_value _ _ hv.1,← min_eq_right he]
      exact hv.2
  · exact ⟨centerLaw c,center_den c hi,by rw [center_value c hi]; exact hl.isGLB⟩

theorem Decided.in_field (h : Decided P K z) :
    ∃ y ∈ ℚ⟮z⟯, IsGLB (values P K z) y := by
  obtain ⟨f,_,hg⟩ := h.formula
  exact ⟨f.value z,(mem_adjoin_simple_iff ℚ _).mpr ⟨f.num,f.den,rfl⟩,hg⟩

theorem Decided.algebraic (h : Decided P K z) (hz : IsAlgebraic ℚ z) :
    ∃ y : ℝ, IsAlgebraic ℚ y ∧ IsGLB (values P K z) y := by
  obtain ⟨y,hy,hg⟩ := h.in_field
  have ha := isAlgebraic_adjoin_simple hz.isIntegral
  have hb : IsAlgebraic ℚ (⟨y,hy⟩ : ℚ⟮z⟯) := ha.isAlgebraic _
  exact ⟨y,IntermediateField.isAlgebraic_iff.mp hb,hg⟩

theorem Decided.rational {q : ℚ} (h : Decided P K (q:ℝ)) :
    ∃ r : ℚ, IsGLB (values P K (q:ℝ)) (r:ℝ) := by
  obtain ⟨f,_,hg⟩ := h.formula
  refine ⟨aeval q f.num / aeval q f.den,?_⟩
  change IsGLB _ (algebraMap ℚ ℝ _)
  rw [map_div₀,← aeval_algebraMap_apply,← aeval_algebraMap_apply]
  exact hg

theorem optimizer.same_law {c d : Center} (hc : optimizer P K c z)
    (hd : optimizer P K d z) (ht : Transcendental ℚ z) (hz : 0 ≤ z) :
    ∀ y : ℝ, 0 < y → c.gap y = d.gap y := by
  have h : (centerLaw c).wedge (centerLaw d) = 0 := by
    by_contra hn
    refine ht ⟨_,hn,?_⟩
    rw [Law.wedge_iff (center_den c hc.2.1) (center_den d hd.2.1),
      center_value c hc.2.1,center_value d hd.2.1]
    exact hc.2.2.unique hd.2.2
  intro y hy
  have h₁ := (c.row_transfer _ hz hy).2 hc.2.1
  have h₂ := (d.row_transfer _ hz hy).2 hd.2.1
  rw [← center_value c h₁,← center_value d h₂,← Law.wedge_iff (center_den c h₁)
    (center_den d h₂),h,map_zero]

end Patterns.Weighted.Joint
