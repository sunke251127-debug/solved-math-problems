import Patterns.JointFirst
import Patterns.JointRational

/-!
# Right-hand alternatives at a long-word threshold

The shortest failing word has an unconditional dichotomy. To identify
that dichotomy with one for exact rational formulas, we state the two
extra hypotheses separately: a cover by finitely many columns (with
unrestricted length), and nonzero right derivatives at valid contacts.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Set

/-- The test concerns the difference from the reference, including
at a corner of the reference. Only contacts at a valid point matter. -/
def Transverse (P K : ℕ) (t : ℝ) : Prop :=
  t ∈ valid P K → ∀ c, contact P K c t →
    ∃ a : ℝ, HasDerivWithinAt (c.diff P K) a (Ioi t) t ∧ a ≠ 0

variable {P K : ℕ} {t : ℝ}

theorem Transverse.downward (h : Transverse P K t) (hv : t ∈ valid P K)
    {c : Center} (hc : contact P K c t) (hf : ∃ᶠ z in 𝓝[>] t, fails P K c z) :
    downward P K c t := by
  obtain ⟨a,ha,hn⟩ := h hv c hc
  refine ⟨hc,a,ha,hn.lt_or_gt.resolve_right ?_⟩
  intro hp
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi t \ {t} = Ioi t by
    ext z
    simp only [mem_Ioi]
    exact and_iff_left_of_imp fun hz => hz.ne'] at ha
  obtain ⟨z,hz,hs,ht⟩ := (hf.and_eventually
    ((ha.eventually_const_lt hp).and self_mem_nhdsWithin)).exists
  rw [slope_def_field,Center.diff,Center.diff,hc.2.2,sub_self,sub_zero] at hs
  exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2.2.le)
    (sub_nonneg.mpr (show t < z from ht).le))

theorem escape_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (h : Transverse P K t) :
    escapes P K t ↔ t ∈ valid P K ∧ ¬∃ c, downward P K c t := by
  constructor
  · intro hx
    refine ⟨?_,fun ⟨_,hd⟩ => hd.bounded hx⟩
    by_contra hv
    exact (fixed_first_of_failure hp hk ht hv).bounded hx
  · rintro ⟨hv,hn⟩
    rw [escape_iff hp hk ht he hv]
    rintro ⟨c,hc,hf⟩
    exact hn ⟨c,h.downward hv hc hf⟩

/-- Even an arbitrary choice among finitely many real rational
functions is impossible in the escaping case. -/
theorem infinite_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hl : RightCover P K t) (h : Transverse P K t) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧ ¬∃ c, downward P K c t := by
  constructor
  · intro hn
    have hv : t ∈ valid P K := by
      by_contra hx
      exact hn (fixed_of_failure hp hk ht.le hx hl).finite
    exact ⟨hv,fun ⟨_,hd⟩ => hn (fixed_of_downward hp hk ht hv hd hl).finite⟩
  · intro hv
    exact ((escape_criterion hp hk ht he h).mpr hv).no_finite ht.le
      (root_attained hp hk ht he hl)

theorem finite_iff_fixed (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hl : RightCover P K t) (h : Transverse P K t) :
    FiniteFormulas P K t ↔ fixedMinimum P K t := by
  refine ⟨fun hf => ?_,fixedMinimum.finite⟩
  by_cases hv : t ∈ valid P K
  · by_cases hd : ∃ c, downward P K c t
    · obtain ⟨_,hc⟩ := hd
      exact fixed_of_downward hp hk ht hv hc hl
    exact False.elim ((infinite_iff hp hk ht he hl h).mpr ⟨hv,hd⟩ hf)
  exact fixed_of_failure hp hk ht.le hv hl

theorem fixed_iff_stable (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hl : RightCover P K t) (h : Transverse P K t) :
    fixedMinimum P K t ↔ stable P K t := by
  rw [← finite_iff_fixed hp hk ht he hl h]
  constructor
  · intro hf
    exact (root_dichotomy hp hk ht he).resolve_right fun hx =>
      hx.no_finite ht.le (root_attained hp hk ht he hl) hf
  · intro hs
    by_contra hn
    exact hs.bounded ((escape_criterion hp hk ht he h).mpr
      ((infinite_iff hp hk ht he hl h).mp hn))

end Patterns.Weighted.Joint
