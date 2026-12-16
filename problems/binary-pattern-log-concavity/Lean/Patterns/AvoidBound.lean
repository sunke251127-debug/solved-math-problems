import Patterns.AvoidTracks

/-! The all-length determinant inequality for the entire
weight-zero model. The extra factor for the first step is required
when the boundary is nonzero. -/

noncomputable section
namespace Patterns.Weighted.Avoid
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (m : Model) (p : ℕ)

private theorem dominated {e : ℝ} (he : 0 ≤ e) (f : Coeffs) (hf : Kernel f) (n : ℕ) :
    ((p:ℝ)+e)*(step p ⊛ f) n ≤ (p:ℝ)*(edge p e ⊛ f) n := by
  simp only [convolve,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (step_dominated p he i) (hf.nn _)

private theorem first_algebra (a b c d P e n s : ℝ)
    (ha : 0 ≤ a) (hp : 0 < P) (he : 0 ≤ e) (hs : 0 ≤ s) (hn : s < n)
    (hc : (P+e)*c ≤ P*d) (h : (s+1)*(n-s)*a*d ≤ s*(n-s-1)*b^2) :
    (s+1)*(n-s)*(P+e)^2*a*c ≤ s*(n-s-1)*(P*(P+e))*b^2 := by
  have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg
    (mul_nonneg (mul_nonneg (show 0 ≤ s+1 by positivity) (sub_nonneg.mpr hn.le)) ha)
    (add_nonneg hp.le he))
  linarith only [hh,mul_le_mul_of_nonneg_left h (show 0 ≤ P*(P+e) by positivity)]

theorem track_bound (hp : 1 ≤ p) (he : m.p=p) (hz : m.z=0)
    (j s n : ℕ) (hj : j ≤ s+1) (hb : 0 < track m p (j+1) (s+1) n) :
    s+1 < n ∧
    (((s+1:ℕ):ℝ)+1)*(n-((s+1:ℕ):ℝ))*mass m (j+1)^2 *
      track m p j s n * track m p (j+2) (s+2) n ≤
    ((s+1:ℕ):ℝ)*(n-((s+1:ℕ):ℝ)-1)*(mass m j*mass m (j+2)) *
      track m p (j+1) (s+1) n^2 := by
  cases j with
  | zero =>
    have hf := zero_factors m p hp s
    have hg := edge_kernel p m.hb
    have ha := hf.cross_bound hg n
    rw [track_one m p hp hz] at ha
    have hs := hf.surplus hg (n := n) (by rwa [track_one m p hp hz])
    have hd := dominated p m.hb _ (hg.product hf.reg) n
    rw [track_one m p hp hz,track_step m p hp hz] at hd
    refine ⟨hs,?_⟩
    simp only [zero_add,mass,hz,zero_mul,add_zero,one_mul,he]
    exact first_algebra _ _ _ _ _ _ _ _ (hf.reg.nn n) (by exact_mod_cast hp) m.hb
      (by positivity) (by exact_mod_cast hs) hd ha
  | succ j =>
    have hf := factors m p hp hz j s (by omega)
    have hg := step_kernel p
    have ha := hf.cross_bound hg n
    rw [track_step m p hp hz,track_step m p hp hz] at ha
    have hs := hf.surplus hg (n := n) (by rwa [track_step m p hp hz])
    refine ⟨hs,?_⟩
    have hh : mass m (j+1)*mass m (j+1+2) = mass m (j+1+1)^2 := by
      rw [mass,hz,zero_mul,add_zero]
      change mass m (j+1)*(m.p*mass m (j+2)) = mass m (j+2)^2
      rw [mass,hz]
      ring
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (mass m (j+1+1)))]

end Patterns.Weighted.Avoid
