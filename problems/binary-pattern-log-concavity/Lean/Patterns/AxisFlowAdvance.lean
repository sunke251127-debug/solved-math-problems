import Patterns.AxisFlowReflected

/-!
# Mean decrease across two slot increments

Use the first interlacing bound and the mean displacement
of the ordinary branch. The jump by two pays the entire
translation by p and hence satisfies the same inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem deep_ordinary_advance (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) :
    ((s:ℝ)+1)*(∑ t ∈ range p, tier m p n i (a+t+1) (s+1)) ≤
    (freeMean (tier m p n i a) s - 11/40*p)*
      (∑ t ∈ range p, tier m p n i (a+t+1) s) := by
  have hw := deep_tier_average m hp hr hi ha hs
  have hl (t : ℕ) (ht : t ∈ range p) :
      ((s:ℝ)+1)*tier m p n i (a+t+1) (s+1) ≤
      freeMean (tier m p n i a) s*tier m p n i (a+t+1) s -
      11/12*(((t:ℝ)+1)*tier m p n i (a+t+1) s) := by
    have hb := ha.step (by have := mem_range.mp ht; omega : a+(t+1) ≤ a+p)
    have he := (deep_offset_bounds m hp hr hi hb hs).1
    have hf := deep_pos m (by omega : 1 ≤ p) hb (show s ≤ 2*R by omega)
    have hg := mul_le_mul_of_nonneg_right he hf.le
    rw [Nat.cast_add,Nat.cast_one,sub_mul,mean_mul hf,firstMoment] at hg
    simp only [Nat.add_assoc]
    linarith only [hg]
  have hu := sum_le_sum hl
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at hu
  linarith only [hu,hw]

theorem ordinary_advance (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    ((s:ℝ)+1)*(∑ t ∈ range p, tier m p n i (a+t+1) (s+1)) ≤
    (freeMean (tier m p n i a) s - 11/40*p)*
      (∑ t ∈ range p, tier m p n i (a+t+1) s) :=
  deep_ordinary_advance m (by omega) hr hi (ha.deep hp) hs

theorem deep_two_advance (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : DeepRoom p R n (i+2) a) (hs : s ≤ R) :
    freeMean (tier m p n (i+2) a) s ≤ freeMean (tier m p n i a) s - 11/40*p := by
  have hp' : 1 ≤ p := by omega
  have hi' : i ≤ R := by omega
  have hb : DeepRoom p R n (i+1) a := ha.fewer (by omega)
  have hd := hb.step le_rfl
  have hf := deep_pos m hp' hd (show s ≤ 2*R by omega)
  have hw := (deep_offset_bounds m hp hr hi' hd hs).1
  have hv := ((deep_interlace m hp hr hi' n).2.bounds hp' hb hs).2
  have hm : ((s:ℝ)+1)*tier m p n i (a+p) (s+1) ≤
      (freeMean (tier m p n i a) s - 11/40*p)*tier m p n i (a+p) s := by
    rw [← show freeMean (tier m p n i (a+p)) s*tier m p n i (a+p) s =
      ((s:ℝ)+1)*tier m p n i (a+p) (s+1) from mean_mul hf]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hw,Nat.cast_nonneg (α:=ℝ) p]) hf.le
  have hl := deep_ordinary_advance m hp hr hi ha hs
  have ht : 0 ≤ ∑ t ∈ range p, tier m p n (i+1) (a+t+1) s := by
    apply sum_nonneg
    intro t h
    exact (deep_pos m hp' (ha.step (by have := mem_range.mp h; omega)) (by omega)).le
  rw [freeMean,div_le_iff₀ (deep_pos m hp' ha (by omega)),firstMoment,tier_two]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply]
  linarith only [hl,mul_le_mul_of_nonneg_right hv ht,mul_le_mul_of_nonneg_left hm m.hz]

theorem two_advance (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : Room p R n (i+2) a) (hs : s ≤ R) :
    freeMean (tier m p n (i+2) a) s ≤ freeMean (tier m p n i a) s - 11/40*p :=
  deep_two_advance m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
