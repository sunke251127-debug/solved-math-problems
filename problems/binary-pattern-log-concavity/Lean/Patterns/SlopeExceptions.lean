import Patterns.SlopeParallel
import Patterns.SlopeFive
import Patterns.SlopeSix
import Patterns.SlopeSeven
import Patterns.RayDetect

/-!
# Six bounded validity sets even though the cap is unbounded

In all six cases the critical score or the preceding even score
supplies an obstruction. The same single observation works for the
whole open ray after its contact.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Joint Ray LongPattern LocalAxis Set Filter

variable {P K : ℕ}

def Exceptional (P K : ℕ) : Prop :=
  P = 5 ∧ (K = 4 ∨ K = 5) ∨ P = 6 ∧ (K = 4 ∨ K = 5) ∨ P = 7 ∧ (K = 4 ∨ K = 6)

theorem exceptional_unbounded_cap (h : Exceptional P K) : cap P K = Ici 0 := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;>
    exact cap_unbounded (by decide) (by decide) (by decide)

theorem exceptional_crossing (h : Exceptional P K) :
    ∃ c : Center, c.base = false ∧ c.start = false ∧ c.p = P ∧
      c.k ≤ firstOddAtLeast K ∧ c.n ≤ 16 ∧ ∃ t, Crossing P K c t := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
  · obtain ⟨t,_,ht⟩ := root5_4
    exact ⟨word5_5,rfl,rfl,rfl,by decide,by decide,t,ht⟩
  · obtain ⟨t,_,ht⟩ := root5_5
    exact ⟨word5_5,rfl,rfl,rfl,by decide,by decide,t,ht⟩
  · obtain ⟨t,_,ht⟩ := root6_4
    exact ⟨word6_4,rfl,rfl,rfl,by decide,by decide,t,ht⟩
  · obtain ⟨t,_,ht⟩ := root6_5
    exact ⟨word6_5,rfl,rfl,rfl,by decide,by decide,t,ht⟩
  · obtain ⟨t,_,ht⟩ := root7_4
    exact ⟨word7_4,rfl,rfl,rfl,by decide,by decide,t,ht⟩
  · obtain ⟨t,_,ht⟩ := root7_6
    exact ⟨word7_6,rfl,rfl,rfl,by decide,by decide,t,ht⟩

theorem top_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (h : P < firstOddAtLeast K) :
    ∃ c : Center, c.k ≤ firstOddAtLeast K ∧ ∀ᶠ z : ℝ in atTop, fails P K c z := by
  obtain ⟨W,⟨hw,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr h
  have hh := window_cap hp hk (le_refl (firstOddAtLeast K))
  rw [cap_eq hp hk hw he] at hh
  apply (final_band hp hk (le_refl (firstOddAtLeast K))).resolve_left
  intro hv
  obtain ⟨_,hi,hl⟩ := (hv.and (eventually_gt_atTop W)).exists
  exact hl.not_ge (hh hi).2

theorem fixed_failure (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : P < firstOddAtLeast K ∨ Exceptional P K) :
    ∃ c : Center, c.k ≤ firstOddAtLeast K ∧ ∀ᶠ z : ℝ in atTop, fails P K c z := by
  rcases h with h|h
  · exact top_failure hp hk h
  obtain ⟨c,_,_,_,hi,_,t,ht⟩ := exceptional_crossing h
  exact ⟨c,hi,(eventually_gt_atTop t).mono fun z hz => ht.right z hz⟩

theorem bounded (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : P < firstOddAtLeast K ∨ Exceptional P K) : BddAbove (valid P K) := by
  obtain ⟨c,_,hf⟩ := fixed_failure hp hk h
  obtain ⟨u,hu⟩ := eventually_atTop.mp hf
  refine ⟨u,?_⟩
  intro z hz
  by_contra! hl
  have he := hu z hl.le
  exact he.2.2.not_ge (hz.2.1 ⟨c,he.1,he.2.1,rfl⟩)

theorem necessary (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ¬ BddAbove (valid P K)) :
    firstOddAtLeast K ≤ P ∧ ¬Exceptional P K :=
  ⟨not_lt.mp fun hh => h (bounded hp hk (.inl hh)),fun hx => h (bounded hp hk (.inr hx))⟩

theorem detection (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : P < firstOddAtLeast K ∨ Exceptional P K) :
    DetectsBoth P K ↔ ∃ N, Table P K N univ := by
  obtain ⟨c,_,hc⟩ := fixed_failure hp hk h
  exact (global_test hp hk).symm.trans (and_iff_left (show FinalTest P K from .inr ⟨c,hc⟩))

end Patterns.Weighted.Slope
