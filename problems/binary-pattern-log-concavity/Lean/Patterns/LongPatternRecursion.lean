import Patterns.LongPatternMean

/-!
# Normalized rows as weighted means

The recursion has the same coefficients at every word length.
Its two-step probability is at most z/p². At activity zero only
the first step sees the boundary weight.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Finset

variable {Z : ℝ} (m : Model Z) {p : ℕ}

def norm (p n s r a : ℕ) := row m p s n r a / mass m r

def chance (r : ℕ) := m.z * mass m r / mass m (r+2)

def edge (r : ℕ) := if r = 0 then m.boundary else 0

theorem chance_nonnegative (r : ℕ) : 0 ≤ chance m r :=
  div_nonneg (mul_nonneg m.hz (mass_pos m _).le) (mass_pos m _).le

theorem chance_le_one (r : ℕ) : chance m r ≤ 1 := by
  rw [chance,div_le_one (mass_pos m _),mass]
  exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans m.hp) (mass_pos m _).le)

theorem growth (r : ℕ) : m.p * mass m r ≤ mass m (r+1) := by
  cases r with
  | zero => simpa only [mass,mul_one] using le_add_of_nonneg_right (a:=m.p) m.hb
  | succ r =>
    rw [mass]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (mass_pos m _).le)

theorem chance_bound (r : ℕ) : chance m r * m.p^2 ≤ m.z := by
  have hh : m.p^2 * mass m r ≤ mass m (r+2) := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (growth m r) (zero_le_one.trans m.hp)).trans (growth m _)
  rw [chance,div_mul_eq_mul_div,div_le_iff₀ (mass_pos m _)]
  linarith only [mul_le_mul_of_nonneg_left hh m.hz]

theorem edge_nonnegative (r : ℕ) : 0 ≤ edge m r := by
  unfold edge
  split
  · exact m.hb
  exact le_rfl

theorem edge_upper (h : m.boundary ≤ 1) (r : ℕ) : edge m r ≤ 1 := by
  unfold edge
  split
  · exact h
  exact zero_le_one

theorem zero (p n s a : ℕ) : norm m p n s 0 a = shifted n s a := by
  simp [norm,mass,row]

theorem one (he : m.p = p) (n s a : ℕ) :
    norm m p n s 1 a = step p m.boundary (shifted n s) a := by
  simp only [norm,mass,row,step,he]

theorem two (he : m.p = p) (n s r a : ℕ) :
    norm m p n s (r+2) a =
      (1 - chance m r) * step p 0 (norm m p n s (r+1)) a +
        chance m r * norm m p n s r (a+p) := by
  have hp : (0:ℝ) < p := he ▸ zero_lt_one.trans_le m.hp
  have hh : 1 - chance m r = (p:ℝ) * mass m (r+1) / mass m (r+2) := by
    rw [chance,one_sub_div (mass_pos m (r+2)).ne']
    rw [show mass m (r+2) - m.z * mass m r = (p:ℝ) * mass m (r+1) by
      rw [mass,he,add_sub_cancel_right]]
  rw [hh]
  simp only [norm,step,zero_mul,add_zero,chance,div_eq_mul_inv,← Finset.sum_mul]
  rw [row]
  have h₀ := mass_pos m r
  have h₁ := mass_pos m (r+1)
  have h₂ := mass_pos m (r+2)
  field_simp

theorem plain (he : m.p = p) (hz : m.z = 0) (n s r a : ℕ) :
    norm m p n s (r+1) a = step p (edge m r) (norm m p n s r) a := by
  cases r with
  | zero =>
    have hh : norm m p n s 0 = shifted n s := funext (zero m p n s)
    rw [hh,one m he]
    rfl
  | succ r => simp [two m he n s r a,edge,chance,hz]

end Patterns.Weighted.LongPattern
