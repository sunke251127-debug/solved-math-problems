import Patterns.PeakTail

/-! The activity expressed in the two scaled variables.
Here y = p(1-x), a = y(1-e)/(1+e). -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier Real

def price (p : ℕ) (y a x : ℝ) := (p:ℝ)^2 * factor y a * (x^2/x^p)

variable {p : ℕ} {x y z a : ℝ}

theorem identity (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hy : y = radius p x) (ha : a = tilt y (share p x z)) :
    z = price p y a x * (1-x^p)^2 := by
  have hi : 0 < y := by rw [hy,radius]; exact mul_pos (by positivity) (sub_pos.mpr h)
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  rw [price,ha,factor_eq hi he he',hy,radius]
  have ht := activity hp hx h hz
  have hh := sub_pos.mpr h
  unfold words at ht
  field_simp at ht ⊢
  linarith only [ht]

private lemma size (hp : 37 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hy : y = radius p x) (ha : a = tilt y (share p x z)) :
    (p:ℝ)^2*a*(1-x^p)^2 ≤ z*(y^3*x^(p-2)) := by
  have hp' : 0 < p := by omega
  have hi : 0 < y := by rw [hy,radius]; exact mul_pos (by positivity) (sub_pos.mpr h)
  have hf : 0 < a ∧ a < y := by
    rw [ha]
    exact tilt_range hi (share_bounds hp' hx h hz).1 (share_bounds hp' hx h hz).2
  have hd := sub_pos.mpr hf.2
  have ht := identity hp' hx h hz hy ha
  have hw : x^p = x^2*x^(p-2) := by rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ p)]
  have he : (p:ℝ)^2*a*(1-x^p)^2 = z*(y*(y-a)^2*x^(p-2)) := by
    conv_rhs => rw [ht,price,factor]
    rw [show x^2/x^p = 1/x^(p-2) by rw [hw]; field_simp]
    field_simp <;> ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show y^3 = y*y^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (sub_le_self _ hf.1.le) 2) hi.le

theorem tilt_le {d : ℝ} (hp : 37 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) (hd : 0 ≤ d)
    (hu : z ≤ 1187300*exp (5.89*d))
    (hy : y = radius p x) (hy' : 12+8*d ≤ y) (ha : a = tilt y (share p x z))
    (ht : edge p^(p-1) ≤ 0.000003)
    (hm : 1187300*(12^3*edge p^(p-2)) ≤ (p:ℝ)^2*2*0.999997^2) :
    a ≤ 2 := by
  have hp' : 0 < p := by omega
  have hi : 0 < y := by linarith
  have hf : 0 < a := by
    rw [ha]
    exact (tilt_range hi (share_bounds hp' hx h hz).1 (share_bounds hp' hx h hz).2).1
  have hy'' : 12 ≤ radius p x := by rw [← hy]; linarith
  have hb := cube hp hx hd (show 12+8*d ≤ radius p x by rwa [← hy])
  rw [← hy] at hb
  have hc : 0.999997 ≤ 1-x^p := by linarith only [tiny hp hx hy'' ht]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (p:ℝ)^2*0.999997^2 by positivity)
  linarith only [size hp hx h hz hy ha,hm,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ y^3*x^(p-2) by positivity),
    mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 1187300 by norm_num),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hc 2)
      (show 0 ≤ (p:ℝ)^2*a by positivity)]

end Patterns.Density.Peak
