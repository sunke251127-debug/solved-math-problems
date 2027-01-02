import Patterns.AxisRoot
import Patterns.LowColumn

/-!
# From literal words to the first correction

The existing first-order expansion of the gap is for individual word
families. We identify its coefficient with the strictly monotone algebraic
profile in AxisRoot for every descending split with minimum length.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter Topology Family Eventual Low

variable {Z : ℝ} (m : Model Z)

private theorem y_mem : y m ∈ Icc (0:ℝ) 1 := by
  have hd := disc_pos m
  have hz := m.hz
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr
    (le_add_of_nonneg_right (by positivity))⟩

private theorem x_sum_pos (i : ℕ) : 0 < x m i + y m := by
  have hp := zero_lt_one.trans_le m.hp
  rw [x, y, ← add_div, sub_add_cancel]
  exact div_pos (div_pos (by have := mass_pos m (i+1); positivity)
    (mass_pos m i)) (disc_pos m)

private theorem x_step (i : ℕ) :
    (y m + x m i) * x m (i+1) = y m * (1 + x m i) := by
  have h₀ := mass_pos m i
  have h₁ := mass_pos m (i+1)
  have hd := disc_pos m
  rw [x, x, y, show i+1+1 = i+2 by omega, mass.eq_3]
  field_simp
  unfold disc
  ring

/-- The first ratio selects the lower branch. Every step interchanges
branches, even at z = 0 where they coincide. -/
theorem ratio_parity (hb : m.boundary = 0) (i : ℕ) :
    x m i = if i%2=0 then lower i (y m) else upper i (y m) := by
  induction i with
  | zero =>
    have hp := zero_lt_one.trans_le m.hp
    simp [x, y, lower, mass, hb, show 2*m.p*m.p-m.p^2=m.p^2 by ring]
  | succ i ih =>
    have h := x_step m i
    have ht := x_sum_pos m i
    have hL := (lower_mem (y_mem m) i).1
    have hU := upper_pos (y_mem m) i
    have pair := paired (y_mem m) i
    apply mul_left_cancel₀ (show y m + x m i ≠ 0 by linarith)
    rw [h, ih]
    by_cases he : i%2=0
    · rw [if_pos he, if_neg (by omega : (i+1)%2 ≠ 0), upper, step]
      field_simp
      linear_combination (y m-1)*pair
    · rw [if_neg he, if_pos (by omega : (i+1)%2 = 0), lower, step]
      field_simp
      linear_combination (y m-1)*pair

variable {P j : ℕ} {z : ℝ} (w : Family Z)

theorem model_coord (hl : w.a + w.b = P) (hz : w.z = z) :
    y w.model = coord P z := by
  have hp : w.model.p = (P:ℝ) := by simp [Family.model, ← hl]
  rw [y, disc, hp, show w.model.z = z from hz]
  rfl

/-- The sign of the coefficient is independent of the split of the extra
pattern into two runs. The score j must be odd. -/
theorem bend_eq (hb : w.base = true) (hs : w.start = true)
    (hl : w.a+w.b = P) (hz : w.z = z) (ho : j%2 = 1) :
    bend w j = firstCoeff P j z := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have hp : w.model.p = (P:ℝ) := by simp [Family.model, ← hl]
  have he : w.model.boundary = 0 := by simp [Family.model,hb,hs]
  rw [bend_formula w hb hs, hp, ratio_parity _ he, ratio_parity _ he, ratio_parity _ he,
    if_pos (by omega : (i+2)%2 = 0), if_pos (by omega : i%2 = 0),
    if_neg (by omega : (i+1)%2 ≠ 0), model_coord w hl hz, firstCoeff, profile]
  simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
  ring

theorem limit_eq (hb : w.base = true) (hs : w.start = true)
    (hl : w.a+w.b = P) (hz : w.z = z) (ho : j%2 = 1) :
    column w.model (w.correction false) j = oddGap j (z/(P:ℝ)^2) := by
  have hp : 1 ≤ P := hl ▸ w.hp
  have hz' : 0 ≤ z := hz ▸ w.hz
  let v := shortest P hp z hz'
  have hm (k : ℕ) : mass w.model k = mass v.model k := by
    have he : w.model.p = v.model.p := by simp [v, shortest, Family.model, ← hl]
    have hu : w.model.z = v.model.z := hz
    have ho' : w.model.boundary = v.model.boundary := by
      simp [v, shortest, Family.model,hb,hs]
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 | 1 => simp [mass, he, ho']
      | i+2 => rw [mass.eq_3, mass.eq_3 v.model, he, hu, ih _ (by omega), ih _ (by omega)]
  rw [← shortest_odd_limit P hp z hz' j ho]
  have h₁ : w.model.degreeShift = v.model.degreeShift := by
    simp [v,shortest,Family.model,hb,hs]
  have h₂ : w.model.rowShift = v.model.rowShift := by
    simp [v,shortest,Family.model,hb,hs]
  change _ = column v.model (v.correction false) j
  simp only [column, gamma, det_eq _ j (by omega), Family.correction, h₁, h₂, hm]

/-- The full first-order asymptotic, with the gap defined by literal
binary words. There is no condition on the sign of the column limit. -/
theorem first_limit (hb : w.base = true) (hs : w.start = true)
    (hl : w.a+w.b = P) (hz : w.z = z) (ho : j%2 = 1) :
    let g := oddGap j (z/(P:ℝ)^2)
    Tendsto (fun n : ℕ => (n:ℝ)*(w.gap false n j - g)) atTop
      (𝓝 (((j:ℝ)+1-g) * firstCoeff P j z)) := by
  have h := gap_first w j (by omega)
  rw [limit_eq w hb hs hl hz ho, bend_eq w hb hs hl hz ho] at h
  exact h

end Patterns.Weighted.Axis
