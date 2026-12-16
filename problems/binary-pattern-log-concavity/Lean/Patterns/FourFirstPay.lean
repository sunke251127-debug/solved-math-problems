import Patterns.FourFirst

/-! Two or three spare positions require the lower bound 4Z. From four
positions on, the sharper loss estimate reduces everything to 6Z. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open EdgePath.Law

namespace Site
variable (a : Site) (w : Law)

theorem first_four (hj : a.j=1) (hw : w.e=true) : 4*w.charge a.j ≤ a.L w^2 := by
  have hs : (a.s:ℝ) ≤ 2 := by exact_mod_cast (show a.s ≤ 2 by have := a.hhi; omega)
  have he : (2:ℝ) ≤ a.e := by exact_mod_cast a.two
  have hm := a.first_terms w hj hw (1/2) (1/3) (by norm_num)
    (by rw [D_eq]; linarith) (by rw [D_eq]; linarith)
  have hz := w.hz
  rw [hj,Law.charge,hw,if_pos rfl,pow_one]
  have ht := pow_le_pow_left₀ (by positivity) hm 2
  nlinarith only [ht,w.hz',sq_nonneg (1-w.z)]

theorem first_six (hj : a.j=1) (hw : w.e=true) (hlen : 4 ≤ a.e) :
    6*w.charge a.j ≤ a.L w^2 := by
  have hs : (a.s:ℝ) ≤ 2 := by exact_mod_cast (show a.s ≤ 2 by have := a.hhi; omega)
  have he : (4:ℝ) ≤ a.e := by exact_mod_cast hlen
  have hm := a.first_terms w hj hw (2/3) (3/5) (by norm_num)
    (by rw [D_eq]; linarith) (by rw [D_eq]; linarith)
  have hz := w.hz
  have hv : 3+w.z/2 ≤ a.L w := by linarith only [hz,hm]
  rw [hj,Law.charge,hw,if_pos rfl,pow_one]
  have ht := pow_le_pow_left₀ (by positivity) hv 2
  nlinarith only [ht,sq_nonneg (3-5*w.z/2)]

theorem first_pays (hj : a.j=1) :
    Pays (a.t w) (w.total (a.r w)) (w.charge a.j) (a.L w) := by
  cases hw : w.e with
  | false => exact a.first_plain w hj hw
  | true =>
    rcases lt_or_ge a.e 4 with he|he
    · have ht : (a.t w:ℝ) ≤ 4 := by
        have hs : a.t w ≤ 4 := by simp [t,h,hj,hw]; omega
        exact_mod_cast hs
      exact pays_short (by positivity) (w.charge_nn _)
        ((mul_le_mul_of_nonneg_right ht (w.charge_nn _)).trans (a.first_four w hj hw))
    · apply pays_long (by positivity) (w.total_nn _) (w.charge_nn _) (a.first_six w hj hw he)
      have hs : (a.s:ℝ) ≤ 2 := by exact_mod_cast (show a.s ≤ 2 by have := a.hhi; omega)
      linarith only [a.first_loss w hj hw,mul_le_mul_of_nonneg_right hs (w.total_nn (a.r w)),
        mul_le_mul_of_nonneg_right (a.t_le w) (sub_nonneg.mpr (a.upper w))]

theorem pays (ho : Odd a.j) (hr : 1 ≤ a.r w) :
    Pays (a.t w) (w.total (a.r w)) (w.charge a.j) (a.L w) := by
  rcases lt_or_ge a.j 3 with h|h
  · obtain ⟨i,hi⟩ := ho
    exact a.first_pays w (by omega)
  exact a.odd_pays w ho h hr

end Site

end Patterns.Four
