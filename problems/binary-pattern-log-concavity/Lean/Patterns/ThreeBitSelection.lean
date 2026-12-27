import Patterns.RayWinners

/-!
# From pointwise exclusions to all eventual minimizers of a score band

A distinguished center below the reference competes only with
a finite set near infinity. The other positions need no common
starting weight for their strict inequalities. A common weight
is obtained after restricting to the table of candidates.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Joint LongPattern LastShift Filter

variable {P K J : ℕ} {c : Center} {F : Center → Prop}

def Selected (P K J : ℕ) (c : Center) (F : Center → Prop) (z : ℝ) : Prop :=
  IsLeast (scores P K J z) (c.gap z) ∧
    ∀ e : Center, CriticalOrder.bandBest P K J e z ↔ F e

theorem select (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hc : c.k ≤ J) (hf : ∀ᶠ z : ℝ in atTop, fails P K c z)
    (he : ∀ e : Center, F e → e.fits P K ∧ e.k ≤ J ∧
      ∀ z : ℝ, 0 < z → 0 < e.row z e.k ∧ c.gap z = e.gap z)
    (hx : ∀ e : Center, e.fits P K → e.k ≤ J → ¬F e →
      ∀ᶠ z : ℝ in atTop, 0 < e.row z e.k → c.gap z < e.gap z) :
    ∀ᶠ z : ℝ in atTop, Selected P K J c F z := by
  obtain ⟨N,hN⟩ := Ray.eventually_complete hp hk hj
  have hu : ∀ᶠ z : ℝ in atTop, ∀ e ∈ list P K J N,
      0 < e.row z e.k → e.gap z ≤ c.gap z → F e := by
    apply (eventually_all_finite (list_finite P K J N)).mpr
    intro e hh
    by_cases h : F e
    · exact Eventually.of_forall fun _ _ _ => h
    exact (hx e hh.1.1 hh.2 h).mono fun _ hs hb hl => ((hs hb).not_ge hl).elim
  filter_upwards [hN,hf,hu,eventually_gt_atTop (0:ℝ)] with z h hf' ht hz
  obtain ⟨y,hy,hl,hs⟩ := h
  have hi : y ≤ c.gap z := hy.1 ⟨c,hf'.1,hc,hf'.2.1,rfl⟩
  have hv : y=c.gap z := by
    rcases hl.1 with rfl|⟨e,⟨hlist,hb⟩,rfl⟩
    · exact (hf'.2.2.not_ge hi).elim
    exact ((he _ (ht e hlist hb hi)).2.2 z hz).2.symm
  subst y
  have ha : IsLeast (scores P K J z) (c.gap z) := ⟨⟨c,hf'.1,hc,hf'.2.1,rfl⟩,hy.1⟩
  refine ⟨ha,fun e => ⟨?_,?_⟩⟩
  · rintro ⟨hm,hh,hb,hg⟩
    have hh' := hg.isGLB.unique hy
    exact ht e (hs ⟨hh,hm,hb,hh'⟩) hb hh'.le
  intro hh
  obtain ⟨hh,hm,hv⟩ := he e hh
  obtain ⟨hb,hg⟩ := hv z hz
  exact ⟨hm,hh,hb,hg ▸ ha⟩

end Patterns.Weighted.ThreeBit
