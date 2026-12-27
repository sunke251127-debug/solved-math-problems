import Patterns.AxisFlowCentralMix

/-!
# Both variance bounds after allowing any boundary weight

The order-relative and width-relative estimates
are propagated together. The boundary weight itself
has no upper restriction in these estimates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem combine_bounds (hp : 55 ≤ p) (hs : 276 ≤ s)
    (hf : MomentBounds p s x v (548/1000) (113/1000))
    (hg : MomentBounds p s y w (548/1000) (113/1000))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : |x-y| ≤ p) :
    MomentBounds p s (u*x+(1-u)*y) (u*v+(1-u)*w+u*(1-u)*(x-y)^2)
      (57/100) (114/1000) := by
  have hm := sub_nonneg.mpr hu'
  have ht := mixture_extra hu hu' h
  have hs' : (277:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast (by omega : 277 ≤ s+1)
  have hl : 205/1000*((s:ℝ)+1)*p ≤ u*x+(1-u)*y := by
    linarith only [mul_le_mul_of_nonneg_left hf.floor hu,mul_le_mul_of_nonneg_left hg.floor hm]
  refine ⟨hl,add_nonneg (add_nonneg (mul_nonneg hu hf.nn) (mul_nonneg hm hg.nn)) ht.1,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hf.scale hu,mul_le_mul_of_nonneg_left hg.scale hm,
      extra_scale (by exact_mod_cast hp : (55:ℝ) ≤ p) hs' hl ht.2]
  linarith only [mul_le_mul_of_nonneg_left hf.width hu,mul_le_mul_of_nonneg_left hg.width hm,
    ht.2,mul_le_mul_of_nonneg_right hs' (sq_nonneg (p:ℝ)),sq_nonneg (p:ℝ)]

theorem pure_to_full (hp : 55 ≤ p) (hs : 276 ≤ s) (hf : PureBounds p s f) :
    FullBounds p s f := by
  have ht := combine_bounds hp hs hf hf le_rfl zero_le_one
    (by rw [sub_self,abs_zero]; positivity)
  simpa only [zero_mul,sub_zero,one_mul,zero_add,add_zero] using ht

theorem full_mixture (hp : 55 ≤ p) (hs : 276 ≤ s)
    (hf : 0 < f s) (hf' : 0 < f (s+1)) (hg : 0 < g s) (hg' : 0 < g (s+1))
    (hz : 0 ≤ z) (h : |freeMean f s-freeMean g s| ≤ p)
    (ht : PureBounds p s f) (hu : PureBounds p s g) : FullBounds p s (f+z • g) := by
  have hk : 0 < (f+z • g) s := add_pos_of_pos_of_nonneg hf (mul_nonneg hz hg.le)
  have he : f s/(f+z • g) s ≤ 1 := by
    rw [div_le_iff₀ hk,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hz hg.le)
  unfold FullBounds
  rw [mixed_mean (x:=z) hf hg hk rfl rfl,combine_spread hf hf' hg hg' hz rfl]
  exact combine_bounds hp hs ht hu (div_pos hf hk).le he h

end Patterns.Weighted.AxisFlow
