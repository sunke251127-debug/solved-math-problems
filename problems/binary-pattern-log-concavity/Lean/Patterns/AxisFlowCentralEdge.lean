import Patterns.AxisFlowCentralBinomial

/-!
# The even endpoint has a bounded boundary term

The first ordinary sum uses the unshifted empty
row as an upper bound. A shift by p costs at most
243, so five squared widths cover every boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem edge_constant (hp : 55 ≤ p) : ((p:ℝ)+1)*243 ≤ 5*(p:ℝ)^2 := by
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [hp',sq_nonneg ((p:ℝ)-55)]

theorem Inside.edge_bound (h : Inside p n 0 (a+p) s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 1 ≤ s) (hm : m.boundary ≤ 1) :
    m.boundary*tier m p n 1 a s ≤ 5*(p:ℝ)^2*tier m p n 0 (a+p) s := by
  have hh : walk m p n 0 a s ≤ (p:ℝ)*tier m p n 0 a s := by
    have ht := sum_le_sum (s:=range p) (fun t _ =>
      base_mono m p n s (by omega : a ≤ a+t+1))
    simpa only [walk,sum_const,card_range,nsmul_eq_mul] using ht
  have hn : 0 ≤ walk m p n 0 a s := sum_nonneg fun _ _ => base_nn m p n _ _
  have hf := base_nn m p n a s
  have hg := base_nn m p n (a+p) s
  have he := (h.base_product m hp hs).trans (mul_le_mul_of_nonneg_right (shift_power hp) hg)
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℝ)+1 by positivity)
  rw [expand_one]
  apply le_trans (mul_le_of_le_one_left (add_nonneg hn (mul_nonneg m.hb hf)) hm)
  linarith only [hh,hu,mul_le_of_le_one_left hf hm,mul_le_mul_of_nonneg_right (edge_constant hp) hg]

theorem Central.endpoint (h : Central p n (2*j+2) s) :
    Inside p n 5 (0+j*p) s := by
  apply Inside.jump
  exact h.reserve.fewer (by omega)

theorem Central.even_sign (h : Central p n (2*j+2) s)
    (m : Model Z) (hm : m.boundary ≤ 1) (hz : m.boundary=0 ∨ 5*(p:ℝ)^2 ≤ m.z) :
    0 ≤ deltaRow m p n (2*j+1) 0 s := by
  have hs := h.order
  have hr := h.right
  have he := (h.reserve.fewer (by omega : 2*j+5 ≤ 2*j+2+7)).delta_even
    m h.width (by omega) (by omega)
  have hg := base_nn m p n (0+j*p+p) s
  have ht : m.boundary*tier m p n 1 (0+j*p) s ≤ m.z*tier m p n 0 (0+j*p+p) s := by
    rcases hz with hz|hz
    · rw [hz,zero_mul]
      exact mul_nonneg m.hz hg
    have hb := h.endpoint.pair.fewer (by decide : 0 ≤ 3)
    exact (hb.edge_bound m h.width (by omega) hm).trans (mul_le_mul_of_nonneg_right hz hg)
  exact le_trans (mul_nonneg (pow_nonneg m.hz _)
    (mul_nonneg (mul_nonneg m.hz hg) (sub_nonneg.mpr ht))) he

end Patterns.Weighted.AxisFlow
