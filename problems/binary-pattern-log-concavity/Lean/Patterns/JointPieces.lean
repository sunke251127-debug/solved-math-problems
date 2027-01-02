import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Archimedean

/-!
# Finite subdivisions by real algebraic numbers

Outside the cutting points a test is constant on each interval of the
positive axis. The value *at* a cutting point is not constrained by the
values on either side. This convention retains isolated successes.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Filter Topology Set

def Pieces (f : ℝ → Prop) : Prop :=
  ∃ s : Set ℝ, s.Finite ∧ (∀ z ∈ s, IsAlgebraic ℚ z) ∧
    ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioi 0 → (∀ z ∈ I, z ∉ s) →
      ∀ x ∈ I, ∀ y ∈ I, (f x ↔ f y)

namespace Pieces

variable {f g : ℝ → Prop} {t : ℝ}

theorem const (h : Prop) : Pieces (fun _ => h) :=
  ⟨∅,finite_empty,by simp,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem congr (hf : Pieces f) (h : ∀ z : ℝ, 0 < z → (f z ↔ g z)) : Pieces g := by
  obtain ⟨s,hs,ha,hc⟩ := hf
  refine ⟨s,hs,ha,?_⟩
  intro I hi hp hm x hx y hy
  exact (h x (hp hx)).symm.trans ((hc I hi hp hm x hx y hy).trans (h y (hp hy)))

theorem neg (hf : Pieces f) : Pieces (fun z => ¬f z) := by
  obtain ⟨s,hs,ha,hc⟩ := hf
  exact ⟨s,hs,ha,fun I hi hp hm x hx y hy => not_congr (hc I hi hp hm x hx y hy)⟩

theorem both (hf : Pieces f) (hg : Pieces g) : Pieces (fun z => f z ∧ g z) := by
  obtain ⟨s,hs,ha,hc⟩ := hf
  obtain ⟨u,hu,hb,hd⟩ := hg
  refine ⟨s ∪ u,hs.union hu,fun z hz => hz.elim (ha z) (hb z),?_⟩
  intro I hi hp hm x hx y hy
  exact and_congr (hc I hi hp (fun z hz h => hm z hz (.inl h)) x hx y hy)
    (hd I hi hp (fun z hz h => hm z hz (.inr h)) x hx y hy)

theorem all {α : Type*} {s : Set α} (hs : s.Finite) {p : α → ℝ → Prop}
    (h : ∀ a ∈ s, Pieces (p a)) : Pieces (fun z => ∀ a ∈ s, p a z) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (const True)
  | @insert a s ha hs ih =>
    have h₁ := h a (mem_insert _ _)
    have h₂ := ih (fun b hb => h b (mem_insert_of_mem _ hb))
    exact (h₁.both h₂).congr fun _ _ => by simp

theorem any {α : Type*} {s : Set α} (hs : s.Finite) {p : α → ℝ → Prop}
    (h : ∀ a ∈ s, Pieces (p a)) : Pieces (fun z => ∃ a ∈ s, p a z) := by
  apply (all hs (p:=fun a z => ¬p a z) (fun a ha => (h a ha).neg)).neg.congr
  intro z _
  simp

theorem positive (p : ℚ[X]) : Pieces (fun z => 0 < aeval z p) := by
  refine ⟨p.rootSet ℝ,p.rootSet_finite ℝ,fun z hz => ⟨p,mem_rootSet.mp hz⟩,?_⟩
  intro I hi _ hm x hx y hy
  have h (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) (h₁ : 0 < aeval a p) :
      0 < aeval b p := by
    have hn : p ≠ 0 := by rintro rfl; simp at h₁
    by_contra! h₂
    obtain ⟨v,hv,he⟩ := hi.intermediate_value hb ha
      (p.continuous_aeval.continuousOn) (show (0:ℝ) ∈ Icc _ _ from ⟨h₂,h₁.le⟩)
    exact hm v hv ((mem_rootSet_of_ne hn).mpr he)
  exact ⟨h x hx y hy,h y hy x hx⟩

theorem right (hf : Pieces f) (ht : 0 ≤ t) :
    (∀ᶠ z in 𝓝[>] t, f z) ∨ ∀ᶠ z in 𝓝[>] t, ¬f z := by
  obtain ⟨s,hs,_,hc⟩ := hf
  have he : (s \ {t})ᶜ ∈ 𝓝[>] t := mem_nhdsWithin_of_mem_nhds
    ((hs.diff.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hp : Ioo t u ⊆ Ioi 0 := fun _ h => ht.trans_lt h.1
  have hm (z : ℝ) (hz : z ∈ Ioo t u) : z ∉ s :=
    fun h => hh hz ⟨h,hz.1.ne'⟩
  obtain ⟨a,h₁,h₂⟩ := exists_between (show t < u from hu)
  have h := hc _ isPreconnected_Ioo hp hm a ⟨h₁,h₂⟩
  by_cases ha : f a
  · exact .inl (eventually_of_mem (Ioo_mem_nhdsGT hu) fun z hz => (h z hz).mp ha)
  · exact .inr (eventually_of_mem (Ioo_mem_nhdsGT hu) fun z hz => mt (h z hz).mpr ha)

theorem near (hf : Pieces f) (ht : 0 < t) (ha : Transcendental ℚ t) :
    ∀ᶠ z in 𝓝 t, f z ↔ f t := by
  obtain ⟨s,hs,hb,hc⟩ := hf
  have h : Ioi 0 ∩ sᶜ ∈ 𝓝 t := inter_mem (Ioi_mem_nhds ht)
    (hs.isClosed.isOpen_compl.mem_nhds (show t ∉ s from fun he => ha (hb t he)))
  obtain ⟨a,b,ht',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with z hz
  exact hc _ isPreconnected_Ioo (fun _ hx => (hh hx).1) (fun _ hx => (hh hx).2) z hz t ht'

end Pieces
end Patterns.Weighted.Joint
