import Patterns.FourFactors
import Mathlib.Algebra.Polynomial.Roots

/-! Group a multiset of roots into real roots and conjugate pairs.
A bound on the sum of the real parts supplies all the needed local bounds. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open scoped ComplexConjugate

def rootProduct (s : Multiset ℂ) (t : ℝ) := (s.map (factor t)).prod

private theorem re_sum {s : Multiset ℂ} (hs : ∀ z ∈ s, 0 ≤ z.re) :
    0 ≤ (s.map Complex.re).sum := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  exact hs z hz

private theorem build {n : ℕ} (s : Multiset ℂ) (hn : s.card=n)
    (hs : ∀ z ∈ s, 0 ≤ z.re) (hc : s.map conj=s) (ht : (s.map Complex.re).sum ≤ 1) :
    ∃ p : ℝ[X], Good (3*n/2) p ∧ ∀ t : ℝ, Complex.ofReal (eval t p) = rootProduct s t := by
  classical
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases s using Multiset.induction_on with
    | empty =>
      refine ⟨1,Good.one _,?_⟩
      simp [rootProduct]
    | cons z s =>
      rw [Multiset.card_cons] at hn
      have hz := hs z (by simp)
      have ho : ∀ a ∈ s, 0 ≤ a.re := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
      rw [Multiset.map_cons,Multiset.sum_cons] at ht
      rw [Multiset.map_cons] at hc
      by_cases he : conj z=z
      · rw [he,Multiset.cons_inj_right] at hc
        have hr := re_sum ho
        obtain ⟨p,hp,hp'⟩ := ih s.card (by omega) s rfl ho hc (by linarith)
        have hl := Good.linear (show 0 < 2-z.re by linarith) (show 0 ≤ 1-z.re by linarith)
        refine ⟨_,(hl.mul hp).raise (by omega),?_⟩
        intro t
        rw [eval_mul,Complex.ofReal_mul,factor_real he,hp']
        simp [rootProduct]
      have hm : conj z ∈ s := by
        have ha : conj z ∈ z ::ₘ s := by rw [← hc]; exact Multiset.mem_cons_self _ _
        exact (Multiset.mem_cons.mp ha).resolve_left he
      obtain ⟨u,rfl⟩ : ∃ u : Multiset ℂ, s=conj z ::ₘ u := ⟨_,(Multiset.cons_erase hm).symm⟩
      rw [Multiset.map_cons,Multiset.sum_cons,Complex.conj_re] at ht
      rw [Multiset.card_cons] at hn
      rw [Multiset.map_cons,starRingEnd_self_apply,Multiset.cons_swap,
        Multiset.cons_inj_right,Multiset.cons_inj_right] at hc
      have hu : ∀ a ∈ u, 0 ≤ a.re := fun a ha => ho a (Multiset.mem_cons_of_mem ha)
      obtain ⟨p,hp,hp'⟩ := ih u.card (by omega) u rfl hu hc (by linarith)
      have hb := box_good (show z.re ≤ 1/2 by linarith [re_sum hu])
      refine ⟨_,(hb.mul hp).raise (by omega),?_⟩
      intro t
      rw [eval_mul,Complex.ofReal_mul,factor_pair,hp']
      simp [rootProduct,mul_assoc]

theorem root_certificate (s : Multiset ℂ) (hs : ∀ z ∈ s, 0 ≤ z.re)
    (hc : s.map conj=s) (ht : (s.map Complex.re).sum ≤ 1) (p : ℝ[X])
    (hp : ∀ t : ℝ, 0 < t → Complex.ofReal (eval t p)=rootProduct s t) :
    Good (3*s.card/2) p := by
  obtain ⟨q,hq,h⟩ := build s rfl hs hc ht
  have he : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht
    exact Complex.ofReal_injective ((hp t ht).trans (h t).symm)
  rwa [he]

end Patterns.Four
