import Patterns.AxisFlowCentralPure
import Patterns.AxisFlowInsideMark

/-!
# The variance cost of a marked boundary

The mixing coefficient is the proportion of mass
at the chosen binomial order. The between-component
term is at most one quarter of the squared width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem combine_spread (hf : 0 < f s) (hf' : 0 < f (s+1))
    (hg : 0 < g s) (hg' : 0 < g (s+1)) (hz : 0 ≤ z)
    (he : u = f s/(f+z • g) s) :
    spread (f+z • g) s = u*spread f s+(1-u)*spread g s+
      u*(1-u)*(freeMean f s-freeMean g s)^2 := by
  have hk : 0 < (f+z • g) s := add_pos_of_pos_of_nonneg hf (mul_nonneg hz hg.le)
  have hk' : 0 < (f+z • g) (s+1) := add_pos_of_pos_of_nonneg hf' (mul_nonneg hz hg'.le)
  have ht : u*(f+z • g) s=f s := by rw [he,div_mul_cancel₀ _ hk.ne']
  have hu : (1-u)*(f+z • g) s=z*g s := by
    rw [sub_mul,one_mul,ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
  have hh : around (f+z • g) s 0 = around f s 0+z*around g s 0 := by
    simp only [around,firstMoment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [around_eq hk hk',around_eq hf hf',around_eq hg hg',
    mixed_mean (x:=z) hf hg hk rfl rfl,← he] at hh
  have hl (x : ℝ) : x*f s = x*u*(f+z • g) s := by rw [mul_assoc,ht]
  have hr (x : ℝ) : z*(x*g s) = x*(1-u)*(f+z • g) s := by rw [mul_assoc x,hu,mul_left_comm]
  rw [hl (spread f s+_),hr (spread g s+_)] at hh
  apply mul_right_cancel₀ hk.ne'
  linarith only [hh]

theorem mixture_extra (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : |x-y| ≤ P) : 0 ≤ u*(1-u)*(x-y)^2 ∧ u*(1-u)*(x-y)^2 ≤ P^2/4 := by
  have hh := mul_nonneg hu (sub_nonneg.mpr hu')
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ht
  exact ⟨mul_nonneg hh (sq_nonneg _),by
    linarith only [ht,mul_nonneg (sq_nonneg (u-1/2)) (sq_nonneg (x-y))]⟩

theorem extra_scale (hp : 55 ≤ P) (hs : 277 ≤ S)
    (hh : 205/1000*S*P ≤ H) (hb : B ≤ P^2/4) :
    (S+548/1000)*B ≤ 22/1000*H*(H+S) := by
  have hs' : 0 < S := by linarith
  have hp' : 0 < P := by linarith
  have ht := (lt_of_lt_of_le (by positivity) hh).le
  have hl := pow_le_pow_left₀ (by positivity) hh 2
  have hu : S+548/1000 ≤ 88/1000*(205/1000*S)^2 := by
    linarith only [sq_nonneg (S-277),hs]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ S+548/1000),
    mul_le_mul_of_nonneg_right hu (sq_nonneg P),hl,mul_nonneg ht hs'.le]

end Patterns.Weighted.AxisFlow
