import Patterns.Matrix
import Patterns.CassiniPoly
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Dimers on a path. The dimer starting at the first vertex has weight c.
All other dimers have weight z. A monomer has weight one. -/

noncomputable section
namespace Patterns.EdgePath

/-- The default requires z ≤ c, used for the comparison to the limiting
mass. The path minors and Newton inequality work up to z = 2c, including
the exceptional cancellation at c = 1, z = 2. -/
structure Law (relaxed : Bool := false) where
  z : ℝ
  c : ℝ
  hz : 0 ≤ z
  hzc : z ≤ cond relaxed (2*c) c
  hc : c ≤ 1

namespace Law

variable {relaxed : Bool} (w : Law relaxed)

theorem c_nn : 0 ≤ w.c := by
  cases relaxed with
  | false => exact w.hz.trans w.hzc
  | true => linarith only [show 0 ≤ 2*w.c from w.hz.trans w.hzc]

theorem le_twice : w.z ≤ 2*w.c := by
  cases relaxed with
  | false => linarith only [w.c_nn, show w.z ≤ w.c from w.hzc]
  | true => exact w.hzc

theorem z_le (w : Law) : w.z ≤ 1 := w.hzc.trans w.hc

/-- Without the exceptional edge. -/
def plain (r i : ℕ) : ℝ := (T r i : ℝ) * w.z ^ (r-i)

/-- The coefficient at i tiles on r vertices. -/
def tile : ℕ → ℕ → ℝ
  | 0, i => w.plain 0 i
  | 1, i => w.plain 1 i
  | _+2, 0 => 0
  | r+2, i+1 => w.plain (r+1) i + w.c*w.plain r i

theorem plain_nn (r i : ℕ) : 0 ≤ w.plain r i :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg w.hz _)

theorem tile_nn (r i : ℕ) : 0 ≤ w.tile r i := by
  match r, i with
  | 0, _ | 1, _ => rw [tile]; exact w.plain_nn _ _
  | _+2, 0 => rw [tile]
  | j+2, i+1 => rw [tile]; exact add_nonneg (w.plain_nn _ _) (mul_nonneg w.c_nn (w.plain_nn _ _))

theorem plain_zero (r i : ℕ) (h : r < i ∨ 2*i < r) : w.plain r i = 0 := by
  have ht : T r i = 0 := by
    have := T_pos_iff r i
    omega
  simp [plain, ht]

theorem tile_zero (r i : ℕ) (h : r < i ∨ 2*i < r) : w.tile r i = 0 := by
  match r, i with
  | 0, _ | 1, _ => rw [tile]; exact w.plain_zero _ _ h
  | _+2, 0 => rw [tile]
  | j+2, i+1 =>
    rw [tile, w.plain_zero (j+1) i (by omega), w.plain_zero j i (by omega)]
    ring

@[simp] theorem tile_start (r : ℕ) : w.tile (r+1) 0 = 0 :=
  w.tile_zero _ _ (by omega)

@[simp] theorem tile_last (r : ℕ) : w.tile r r = 1 := by
  match r with
  | 0 | 1 => simp [tile, plain, T]
  | i+2 =>
    rw [tile, w.plain_zero i (i+1) (by omega)]
    simp [plain, T]

theorem plain_step (r i : ℕ) :
    w.plain (r+2) (i+1) = w.plain (r+1) i + w.z*w.plain r i := by
  by_cases hi : i ≤ r
  · simp only [plain, Cassini.T_recur, Nat.cast_add,
      show r+2-(i+1)=r+1-i by omega, show r+1-i=r-i+1 by omega, pow_succ]
    ring
  · by_cases hj : i = r+1
    · subst i
      simp [plain, T]
    · rw [w.plain_zero (r+2) (i+1) (by omega), w.plain_zero (r+1) i (by omega),
        w.plain_zero r i (by omega)]
      ring

/-- First-step conditioning and last-step conditioning give the same row. -/
theorem tile_step (r i : ℕ) :
    w.tile (r+3) (i+1) = w.tile (r+2) i + w.z*w.tile (r+1) i := by
  cases i with
  | zero =>
    rw [w.tile_zero (r+3) (0+1) (by omega), tile_start, tile_start]
    ring
  | succ i =>
    cases r with
    | zero =>
      rw [tile, tile, tile, plain_step]
      by_cases hi : i = 0
      · subst i; simp [plain,T, add_comm]
      · rw [w.plain_zero 1 (i+1) (by omega), w.plain_zero 0 i (by omega)]; ring
    | succ r =>
      rw [tile, tile, tile, plain_step, plain_step]
      ring

theorem tile_two (i : ℕ) :
    w.tile 2 (i+1) = w.tile 1 i + w.c*w.tile 0 i := by
  rw [tile, tile, tile]

private theorem T_long {a b i j : ℕ} (hab : a ≤ b) (hij : i ≤ j) :
    T b i * T a j ≤ T a i * T b j := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    by_cases h : T (b+1) i * T a j = 0
    · rw [h]; omega
    have hp := (T_pos_iff (b+1) i).mp
      (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero h))
    have hq := (T_pos_iff a j).mp
      (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h))
    have hj := (T_pos_iff b j).mpr (by omega)
    apply Nat.le_of_mul_le_mul_right _ hj
    calc
      _ = (T (b+1) i * T b j) * T a j := by ring
      _ ≤ (T b i * T (b+1) j) * T a j := Nat.mul_le_mul_right _ (T_minor b i j hij)
      _ = (T b i * T a j) * T (b+1) j := by ring
      _ ≤ (T a i * T b j) * T (b+1) j := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem plain_minor {a b i j : ℕ} (hab : a ≤ b) (hij : i ≤ j) :
    w.plain b i * w.plain a j ≤ w.plain a i * w.plain b j := by
  by_cases hj : j ≤ a
  · have ht : (T b i:ℝ)*T a j ≤ (T a i:ℝ)*T b j := by
      exact_mod_cast T_long hab hij
    have hz := mul_le_mul_of_nonneg_right ht (pow_nonneg w.hz (b-i+(a-j)))
    rw [pow_add] at hz
    unfold plain
    rw [mul_mul_mul_comm, mul_mul_mul_comm (T a i:ℝ), ← pow_add,
      show b-i+(a-j)=a-i+(b-j) by omega, ← pow_add]
    rw [← pow_add, show b-i+(a-j)=a-i+(b-j) by omega] at hz
    exact hz
  · rw [w.plain_zero a j (by omega), mul_zero]
    exact mul_nonneg (w.plain_nn _ _) (w.plain_nn _ _)

/-- Adjacent path rows are ordered by likelihood ratios, including zero weights. -/
theorem tile_minor (r i j : ℕ) (hij : i ≤ j) :
    w.tile (r+1) i * w.tile r j ≤ w.tile r i * w.tile (r+1) j := by
  by_cases hi : i = 0
  · rw [hi, tile_start, zero_mul]
    exact mul_nonneg (w.tile_nn _ _) (w.tile_nn _ _)
  by_cases hj : r < j
  · rw [w.tile_zero r j (by omega), mul_zero]
    exact mul_nonneg (w.tile_nn _ _) (w.tile_nn _ _)
  obtain ⟨i,rfl⟩ : ∃ k, i=k+1 := ⟨i-1, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ k, j=k+1 := ⟨j-1, by omega⟩
  have hij' : i ≤ j := by omega
  match r with
  | 0 => omega
  | 1 => rw [show j=i by omega, mul_comm]
  | a+2 =>
    simp only [tile]
    have h₁ := w.plain_minor (a:=a+1) (b:=a+2) (by omega) hij'
    have h₂ := w.plain_minor (a:=a) (b:=a+2) (by omega) hij'
    have h₃ := w.plain_minor (a:=a) (b:=a+1) (by omega) hij'
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ w.c_nn,
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg w.c)]

end Law
end Patterns.EdgePath
