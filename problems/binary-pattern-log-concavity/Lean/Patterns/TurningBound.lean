import Patterns.AxisRoot
import Mathlib.Tactic.LinearCombination

/-!
# A quantitative decrease of the first correction

The last continued-fraction step gains at least half the difference
of its two inputs in the discriminant coordinate. Both losses in
the profile decrease, so the same lower bound holds for the profile.
The corresponding weight slope is bounded away from zero locally.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Axis Set Filter Topology

variable {u v t z : ℝ} {P j : ℕ}

theorem upper_gain (i : ℕ) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v) :
    (v-u)/2 ≤ upper (i+1) v - upper (i+1) u := by
  let a := upper i u
  let b := upper i v
  have ha : a ∈ Icc (0:ℝ) 1 := upper_mem hu i
  have hb : 0 ≤ b := (upper_mem hv i).1
  have hab : a ≤ b := upper_mono i hu hv h
  have ha' := ha.1
  have h₁ : step v a ≤ step v b := by
    unfold step
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hab)]
  have h₂ : step v a - step u a = (v-u)/(1+a) := by rw [step,step,← sub_div]; ring
  calc
    _ ≤ (v-u)/(1+a) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by positivity) (by linarith only [ha.2])
    _ = step v a - step u a := h₂.symm
    _ ≤ _ := sub_le_sub h₁ le_rfl

theorem profile_gain (P : ℕ) (hj : 1 ≤ j) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v) :
    (v-u)/2 ≤ profile P j v - profile P j u := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  have a := mul_le_mul_of_nonneg_left (right_anti (i+1) hu hv h)
    (sq_nonneg (((i+1:ℕ):ℝ)+2))
  have b := mul_le_mul_of_nonneg_left (left_anti i hu hv h)
    (sq_nonneg ((i+1:ℕ):ℝ))
  simp only [profile,Nat.add_one_sub_one]
  linarith only [a,b,upper_gain i hu hv h]

def slopeBound (P : ℕ) (t : ℝ) : ℝ := 2*(P:ℝ)^2 / ((P:ℝ)^2 + 4*(t+1))^2

theorem slopeBound_pos (hp : 1 ≤ P) (ht : 0 ≤ t) : 0 < slopeBound P t := by
  unfold slopeBound
  positivity

theorem first_drop (hp : 1 ≤ P) (hj : 1 ≤ j) (ht : 0 ≤ t)
    (he : firstCoeff P j t = 0) (hz : t < z) (hu : z ≤ t+1) :
    firstCoeff P j z / (z-t) ≤ -slopeBound P t := by
  have hz' := ht.trans hz.le
  have hg := profile_gain P hj (coord_mem hp hz') (coord_mem hp ht)
    (coord_anti hp ht hz' hz).le
  change _ ≤ firstCoeff P j t - firstCoeff P j z at hg
  rw [he] at hg
  have hid : (coord P t - coord P z)/2 =
      (z-t)*(2*(P:ℝ)^2) / (((P:ℝ)^2+4*z)*((P:ℝ)^2+4*t)) := by
    unfold coord
    field_simp
    ring
  rw [hid] at hg
  have h : (z-t)*slopeBound P t ≤ (z-t)*(2*(P:ℝ)^2) /
      (((P:ℝ)^2+4*z)*((P:ℝ)^2+4*t)) := by
    rw [slopeBound,← mul_div_assoc,sq ((P:ℝ)^2+4*(t+1))]
    apply div_le_div_of_nonneg_left (by have := sub_pos.mpr hz; positivity) (by positivity)
    exact mul_le_mul (by linarith only [hu]) (by linarith) (by positivity) (by positivity)
  rw [div_le_iff₀ (sub_pos.mpr hz)]
  linarith only [h,hg]

end Patterns.Weighted.Turning
