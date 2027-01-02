import Patterns.ContactLocation
import Patterns.JointSwitch

/-!
# A switch test from the short-row hypotheses alone on p < 55

For the remaining long patterns an individual right test is enough.
It need not use derivatives, be uniform, or supply a list of columns.
In particular, no transversality assumption is needed in this version
of the local criterion.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Set Topology

def LongPass (P K : ℕ) (t : ℝ) : Prop :=
  t ∈ valid P K → ∀ c : Center, 55 ≤ c.p → contact P K c t →
    ∀ᶠ z in 𝓝[>] t, ¬fails P K c z

def shortTie (P K : ℕ) (t : ℝ) : Prop :=
  ∃ c, contact P K c t ∧ c.p ≤ 24

variable {P K : ℕ} {t : ℝ} {d : Contacts P K}

theorem LongPass.of_right (h : t ∈ valid P K → ∀ᶠ z in 𝓝[>] t, z ∈ longer P K) :
    LongPass P K t := by
  intro hv c hc ht
  filter_upwards [h hv] with y hy
  exact fun h' => h'.2.2.not_ge (hy.2 c ⟨hc,ht.1.2⟩ h'.2.1)

theorem LongPass.of_rising (h : t ∈ valid P K → ∀ c : Center, 55 ≤ c.p → contact P K c t →
    ∃ a : ℝ, HasDerivWithinAt (c.diff P K) a (Ioi t) t ∧ 0 < a) :
    LongPass P K t := by
  intro hv c hp hc
  obtain ⟨a,ha,hn⟩ := h hv c hp hc
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi t \ {t} = Ioi t by
    ext y
    simp only [mem_Ioi]
    exact and_iff_left_of_imp fun hy => hy.ne'] at ha
  filter_upwards [ha.eventually_const_lt hn,self_mem_nhdsWithin] with y hy hyt
  intro hf
  rw [slope_def_field,Center.diff,Center.diff,hc.2.2,sub_self,sub_zero] at hy
  exact hy.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf.2.2.le)
    (sub_nonneg.mpr (show t < y from hyt).le))

variable (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K) (hr : Restoration d)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)

include hp hu hk hr ht he

theorem short_criterion (hl : LongPass P K t) (hv : t ∈ valid P K) :
    stable P K t ↔ shortTie P K t := by
  have hs := no_corner (by omega) ht.le he
  rw [fixed_first_iff (by omega) hk ht he hv]
  constructor
  · rintro ⟨c,hc,hf⟩
    have h : c.p < 55 := by
      by_contra! h
      obtain ⟨z,hy,hz⟩ := (hf.and (hl hv c h hc)).exists
      exact hz hy
    exact ⟨c,hc,(hc.location hp hu hk hr hv h hs).1⟩
  · rintro ⟨c,hc,h⟩
    have hd := (hc.location hp hu hk hr hv (by omega) hs).2.1
    exact ⟨c,hc,hd.fails_right⟩

theorem short_switch (hl : LongPass P K t) (hf : RightCover P K t) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧ ¬shortTie P K t := by
  have hp' : 1 ≤ P := by omega
  constructor
  · intro hn
    have hv : t ∈ valid P K := by
      by_contra hx
      exact hn (fixed_of_failure hp' hk ht.le hx hf).finite
    refine ⟨hv,?_⟩
    rintro ⟨c,hc,h⟩
    have hd := (hc.location hp hu hk hr hv (by omega) (no_corner hp' ht.le he)).2.1
    exact hn (fixed_of_downward hp' hk ht hv hd hf).finite
  · rintro ⟨hv,hn⟩
    have hx := (root_dichotomy hp' hk ht he).resolve_left fun h =>
      hn ((short_criterion hp hu hk hr ht he hl hv).mp h)
    exact hx.no_finite ht.le (root_attained hp' hk ht he hf)

end Patterns.Weighted.Joint
