import Patterns.AxisFlowRetention

/-!
# A uniform displacement for the ordinary branch

Pair the shifts t+1 and p−t. Each has at least three
sevenths of the other's mass. This gives a mean shift
of at least 3p/10 before accounting for the Pascal defect.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem reflection_le (p : ℕ) (f g : ℕ → ℝ)
    (h : ∀ t ∈ range p, f t + f (p-1-t) ≤ g t + g (p-1-t)) :
    ∑ t ∈ range p, f t ≤ ∑ t ∈ range p, g t := by
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_range_reflect f p,sum_range_reflect g p] at hs
  linarith only [hs]

theorem step_average (p : ℕ) (f : ℕ → ℝ) (hn : ∀ t ∈ range p, 0 ≤ f t)
    (h : ∀ t ∈ range p, ∀ u ∈ range p, 3*f t ≤ 7*f u) :
    3/10*p * (∑ t ∈ range p, f t) ≤ ∑ t ∈ range p, ((t:ℝ)+1)*f t := by
  rw [mul_sum]
  apply reflection_le
  intro t ht
  let u := p-1-t
  have hu : u ∈ range p := by
    have := mem_range.mp ht
    exact mem_range.mpr (by unfold u; omega)
  have he : (p:ℝ) = t+u+1 := by
    have := mem_range.mp ht
    exact_mod_cast (show p=t+u+1 by unfold u; omega)
  have h₁ := mul_le_mul_of_nonneg_left (h t ht u hu) (Nat.cast_nonneg (α:=ℝ) u)
  have h₂ := mul_le_mul_of_nonneg_left (h u hu t ht) (Nat.cast_nonneg (α:=ℝ) t)
  change 3/10*(p:ℝ)*f t + 3/10*(p:ℝ)*f u ≤ ((t:ℝ)+1)*f t + ((u:ℝ)+1)*f u
  rw [he]
  linarith only [h₁,h₂,hn t ht,hn u hu]

theorem deep_tier_average (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) :
    3/10*(p:ℝ)*(∑ t ∈ range p, tier m p n i (a+t+1) s) ≤
    ∑ t ∈ range p, ((t:ℝ)+1)*tier m p n i (a+t+1) s := by
  have hp' : 1 ≤ p := by omega
  have ht (t : ℕ) (h : t ∈ range p) : DeepRoom p R n i (a+(t+1)) :=
    ha.step (by have := mem_range.mp h; omega)
  simp only [Nat.add_assoc]
  apply step_average
  · exact fun t h => (deep_pos m hp' (ht t h) (by omega)).le
  intro t h u g
  have hl := tier_mono m hp' (ht t h).basic (show s ≤ 2*R by omega)
  have hu := deep_retained_mass m hp hr hi (ht u g) hs (mem_range.mp g)
  linarith only [hl,hu]

theorem tier_average (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    3/10*(p:ℝ)*(∑ t ∈ range p, tier m p n i (a+t+1) s) ≤
    ∑ t ∈ range p, ((t:ℝ)+1)*tier m p n i (a+t+1) s :=
  deep_tier_average m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
