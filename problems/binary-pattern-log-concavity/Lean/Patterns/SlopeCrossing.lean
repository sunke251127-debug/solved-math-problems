import Patterns.SlopeLine

/-!
# Permanent failure from a literal affine center

Every crossing here is a contact of a particular center. All weights
above it are globally invalid. Earlier failure by another center is
compatible with this conclusion.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Joint Filter Set

variable {P K : ℕ} {c : Center} {t z u v : ℝ}

structure Crossing (P K : ℕ) (c : Center) (t : ℝ) : Prop where
  one_lt : 1 < t
  algebraic : IsAlgebraic ℚ t
  at_point : contact P K c t
  left : ∀ z : ℝ, 0 ≤ z → z < t → reference P K z < c.gap z
  right : ∀ z : ℝ, t < z → fails P K c z

theorem Descends.crossing (h : Descends P K c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ t, Crossing P K c t := by
  obtain ⟨a,b,hb,he⟩ := h.line
  have ha := unit_strict hp hk ⟨le_rfl,zero_le_one⟩ c h.fits (h.support _ le_rfl)
  rw [he _ le_rfl,reference_zero _ hk,mul_zero,sub_zero] at ha
  obtain ⟨t,⟨ht,hh⟩,_⟩ := cutoff hp hk ha hb
  have hc : contact P K c t := ⟨h.fits,h.support _ ht.le,(he t ht.le).trans hh⟩
  have h₁ : 1 < t := lt_of_not_ge fun hl =>
    (unit_strict hp hk ⟨ht.le,hl⟩ c h.fits hc.2.1).ne hc.2.2.symm
  refine ⟨t,h₁,hc.algebraic hp hk ht.le,hc,?_,?_⟩
  · intro z hz hl
    rw [he z hz]
    exact before hp hb hz hh hl
  intro z hz
  have hz' := ht.le.trans hz.le
  exact ⟨h.fits,h.support z hz',(he z hz').trans_lt (after hp hb ht.le hh hz)⟩

theorem Crossing.pos (h : Crossing P K c t) : 0 < t := zero_lt_one.trans h.one_lt

theorem Crossing.contact_iff (h : Crossing P K c t) (hz : 0 ≤ z) :
    contact P K c z ↔ z = t := by
  refine ⟨fun hc => ?_,fun e => e.symm ▸ h.at_point⟩
  rcases lt_trichotomy z t with hl|he|hr
  · exact ((h.left z hz hl).ne hc.2.2.symm).elim
  · exact he
  exact ((h.right z hr).2.2.ne hc.2.2).elim

theorem Crossing.fails_iff (h : Crossing P K c t) (hz : 0 ≤ z) :
    fails P K c z ↔ t < z := by
  refine ⟨fun hf => ?_,h.right z⟩
  rcases lt_trichotomy z t with hl|he|hr
  · exact (hf.2.2.not_ge (h.left z hz hl).le).elim
  · subst z
    exact (hf.2.2.ne h.at_point.2.2).elim
  exact hr

theorem Crossing.bound (h : Crossing P K c t) : valid P K ⊆ Icc 0 t := by
  intro z hz
  refine ⟨hz.1,le_of_not_gt fun ht => ?_⟩
  obtain ⟨hc,hb,hf⟩ := h.right z ht
  exact hf.not_ge (hz.2.1 ⟨c,hc,hb,rfl⟩)

theorem Crossing.enclose (h : Crossing P K c t) (hu : 0 ≤ u)
    (hl : reference P K u < c.gap u) (hv : 0 ≤ v) (hr : c.gap v < reference P K v) :
    u < t ∧ t < v := by
  constructor
  · rcases lt_trichotomy u t with hx|hx|hx
    · exact hx
    · subst u
      exact (hl.ne h.at_point.2.2.symm).elim
    exact (hl.asymm (h.right u hx).2.2).elim
  rcases lt_trichotomy v t with hx|hx|hx
  · exact (hr.asymm (h.left v hv hx)).elim
  · subst v
    exact (hr.ne h.at_point.2.2).elim
  exact hx

end Patterns.Weighted.Slope
