import Patterns.ManyRootsFactor
import Patterns.JointPieces

/-!
# Positive roots from alternating sample values

A strict sign at each endpoint gives an open isolating interval.
Once two or four roots have been found the factorization determines
the full polynomial, including its leading coefficient.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Set

variable {f : ℝ → ℝ} {A B C D E a b c d : ℝ}

theorem falling (hf : Continuous f) (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Ioo a b, f x=0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hb.le,ha.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact ha.ne' he
  rintro rfl
  exact hb.ne he

theorem rising (hf : Continuous f) (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Ioo a b, f x=0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact ha.ne he
  rintro rfl
  exact hb.ne' he

theorem two_intervals (ha : 0 < a) (hb : a < b) (h₀ : 0 < poly2 A B C 0)
    (h₁ : poly2 A B C a < 0) (h₂ : 0 < poly2 A B C b) :
    ∃ s ∈ Ioo 0 a, ∃ t ∈ Ioo a b, ∀ z, poly2 A B C z = A*(z-s)*(z-t) := by
  have hf : Continuous (poly2 A B C) := by
    unfold poly2
    fun_prop
  obtain ⟨s,hs,hs'⟩ := falling hf ha h₀ h₁
  obtain ⟨t,ht,ht'⟩ := rising hf hb h₁ h₂
  exact ⟨s,hs,t,ht,factor_two (hs.2.trans ht.1) hs' ht'⟩

theorem four_intervals (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d)
    (h₀ : 0 < poly4 A B C D E 0) (h₁ : poly4 A B C D E a < 0)
    (h₂ : 0 < poly4 A B C D E b) (h₃ : poly4 A B C D E c < 0)
    (h₄ : 0 < poly4 A B C D E d) :
    ∃ s ∈ Ioo 0 a, ∃ t ∈ Ioo a b, ∃ u ∈ Ioo b c, ∃ v ∈ Ioo c d,
      ∀ z, poly4 A B C D E z = A*(z-s)*(z-t)*(z-u)*(z-v) := by
  have hf : Continuous (poly4 A B C D E) := by
    unfold poly4 poly3 poly2
    fun_prop
  obtain ⟨s,hs,hs'⟩ := falling hf ha h₀ h₁
  obtain ⟨t,ht,ht'⟩ := rising hf hb h₁ h₂
  obtain ⟨u,hu,hu'⟩ := falling hf hc h₂ h₃
  obtain ⟨v,hv,hv'⟩ := rising hf hd h₃ h₄
  exact ⟨s,hs,t,ht,u,hu,v,hv,factor_four (hs.2.trans ht.1) (ht.2.trans hu.1)
    (hu.2.trans hv.1) hs' ht' hu' hv'⟩

end Patterns.Weighted.ManyRoots
