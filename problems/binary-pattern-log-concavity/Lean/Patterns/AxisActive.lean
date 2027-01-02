import Patterns.AxisRatio

/-!
# At or beyond a long-word root the odd branch is active

A Cassini identity controls both differences in the first correction.
This rules out a switch of the minimum in the reference formula at any
point where that correction is nonpositive.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Family Eventual Low Switch
variable {P K j : ℕ} {z u : ℝ}

private theorem ratio_difference {Z : ℝ} (m : Model Z) (hb : m.boundary = 0)
    (i : ℕ) (hi : i%2 = 0) :
    x m (i+1) - x m i = (y m + x m i)*(m.z^(i+1)/mass m (i+1)^2) := by
  have hc := cassini m i
  rw [hb, zero_mul, zero_sub, (Nat.even_iff.mpr hi).neg_pow, mul_neg, ← pow_succ] at hc
  have h₀ := mass_pos m i
  have h₁ := mass_pos m (i+1)
  have hd := disc_pos m
  rw [x,x,y, show i+1+1=i+2 by omega]
  field_simp
  linear_combination -2*m.p * mass m (i+1) * hc

theorem left_loss (hp : 1 ≤ P) (hz : 0 ≤ z) (i : ℕ) (hi : i%2 = 0) :
    let u := coord P z
    upper (i+1) u - lower i u = (u + lower i u)*loss (i+1) (z/(P:ℝ)^2) := by
  let w := shortest P hp z hz
  have hb : w.model.boundary = 0 := rfl
  have h := ratio_difference w.model hb i hi
  rw [ratio_parity _ hb, ratio_parity _ hb, if_neg (by omega : (i+1)%2 ≠ 0),
    if_pos hi, model_coord w (P:=P) (z:=z) rfl rfl] at h
  have hq : w.model.z^(i+1)/mass w.model (i+1)^2 = loss (i+1) (z/(P:ℝ)^2) := by
    rw [show w.model.z = z from rfl, show mass w.model (i+1) = _ from
      shortest_mass P hp z hz (i+1), loss, div_pow, mul_pow, ← pow_mul (P:ℝ),
      mul_comm (i+1) 2, pow_mul, div_mul_eq_div_div]
  rw [hq] at h
  exact h

private theorem lower_step (hu : u ∈ Icc (0:ℝ) 1) (i : ℕ) :
    lower i u ≤ lower (i+1) u := by
  have ha := (lower_mem hu i).1
  rw [lower.eq_2, step, le_div_iff₀ (by positivity)]
  linarith only [paired hu i, mul_nonneg ha (width_nonneg hu i)]

private theorem scale_order {i k : ℕ} (h : i ≤ k) : scale 1 i ≤ scale 1 k := by
  have h' : (i:ℝ) ≤ k := by exact_mod_cast h
  unfold scale
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h']

private theorem loss_test (i : ℕ) (t : ℝ) (h : scale 1 i ≤ oddGap (i+1) t) :
    ((i:ℝ)+2)^3 * loss (i+1) t ≤ 1 := by
  unfold oddGap scale at h
  push_cast at h
  field_simp at h
  linarith only [h]

/-- A nonpositive first correction forces a strict choice between the two
candidates. This includes an even cutoff, where the scale can be active. -/
theorem odd_active (hp : 1 ≤ P) (hz : 0 ≤ z)
    (hn : j ≤ K+1) (ho : j%2 = 1) (hc : firstCoeff P j z ≤ 0) :
    oddGap j (z/(P:ℝ)^2) < scale 1 K := by
  by_contra! h
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  let u := coord P z
  let t := z/(P:ℝ)^2
  have hu : u ∈ Icc (0 : ℝ) 1 := coord_mem hp hz
  have he : 0 ≤ loss (i+1) t := div_nonneg (pow_nonneg (by unfold t; positivity) _) (sq_nonneg _)
  have hl : upper (i+1) u - lower i u ≤ 2*loss (i+1) t := by
    have eq := left_loss hp hz i (by omega)
    dsimp only at eq
    exact eq.trans_le (mul_le_mul_of_nonneg_right
      (by linarith only [hu.2,(lower_mem hu i).2] : u + lower i u ≤ 2) he)
  have hr := (sub_le_sub_left ((lower_step hu i).trans (lower_step hu (i+1)))
    (upper (i+1) u)).trans hl
  have hs := loss_test i t ((scale_order (by omega : i ≤ K)).trans h)
  have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have hb : ((i:ℝ)+2)^2 + 1 ≤ ((i:ℝ)+2)^3 := by
    nlinarith only [hi, sq_nonneg (i:ℝ), mul_nonneg hi (sq_nonneg (i:ℝ))]
  have hm := (mul_le_mul_of_nonneg_right hb he).trans hs
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have ha := upper_pos hu (i+1)
  change profile P (i+1) u ≤ 0 at hc
  simp only [profile, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at hc
  linarith only [hc, hp', ha, hm,
    mul_le_mul_of_nonneg_left hl (sq_nonneg ((i:ℝ)+1)),
    mul_le_mul_of_nonneg_left hr (sq_nonneg ((i:ℝ)+3))]

end Patterns.Weighted.Axis
