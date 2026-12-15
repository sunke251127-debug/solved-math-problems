import Patterns.ConvSum

/-! Arbitrary finite batches, with optional tilts and lower truncations. -/

noncomputable section
namespace Patterns.Conv
open Finset

def gap (s : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ)+s+1) * (1 - a (k-1)*a (k+1)/a k^2)

variable {s c : ℝ} {a : ℕ → ℝ}

theorem gap_iff {i : ℕ} (hi : 0 < a (i+1)) :
    c < gap s a (i+1) ↔
      ((i:ℝ)+s+2) * (a i*a (i+2)) < ((i:ℝ)+s+2-c) * a (i+1)^2 := by
  rw [gap, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem Strict.gap_gt (h : Strict s c a) {k : ℕ} (hk : 0 < k) (hi : 0 < a k) :
    c < gap s a k := by
  cases k with
  | zero => omega
  | succ i => exact (gap_iff hi).mpr (h i hi)

theorem bound_of_strict (hs : 0 ≤ s) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hi : IntervalRow a) (h : Strict s c a) : Bound s c a := by
  refine ⟨hs, hc, hc1, ha, hi, ?_⟩
  intro i
  rcases (ha i).eq_or_lt with e|e
  · rw [← e, zero_mul, mul_zero]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) (sq_nonneg _)
  rcases (ha (i+2)).eq_or_lt with e'|e'
  · rw [← e', mul_zero, mul_zero]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) (sq_nonneg _)
  exact (h i (hi (by omega) (by omega) e e')).le

structure Input where
  offset : ℝ
  values : ℕ → ℝ

def point (k : ℕ) : ℝ := if k = 0 then 1 else 0

theorem convolve_point (a : ℕ → ℝ) : convolve a point = a := by
  funext n
  unfold convolve
  rw [sum_eq_single n]
  · simp [point]
  · intro i hi hne
    have := mem_range.mp hi
    simp [point, show n-i ≠ 0 by omega]
  · simp

def batch : List Input → Input
  | [] => ⟨0, point⟩
  | a :: l => ⟨a.offset + (batch l).offset, convolve a.values (batch l).values⟩

theorem batch_offset (l : List Input) :
    (batch l).offset = (l.map Input.offset).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [batch, List.map_cons, List.sum_cons, ih]

structure Controlled (c : ℝ) (r : Input) : Prop where
  bound : Bound r.offset c r.values
  strict : Strict r.offset c r.values

theorem batch_controlled (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {l : List Input} (hl : ∀ r ∈ l, Controlled c r) : Controlled c (batch l) := by
  induction l with
  | nil =>
    have hi : IntervalRow point := by
      intro i j k hij hjk h1 h2
      have he : k = 0 := by by_contra e; simp [point, e] at h2
      simp [point, show j = 0 by omega]
    have he : Strict 0 c point := by intro i h; simp [point] at h
    exact ⟨bound_of_strict le_rfl hc hc1 (by intro i; change 0 ≤ point i; unfold point; split <;> simp) hi he, he⟩
  | cons a l ih =>
    have h := hl a List.mem_cons_self
    have hv := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    exact ⟨h.bound.convolve_bound hv.bound,
      h.bound.strict_of_strict hv.bound h.strict hv.strict⟩

/-- Keep scores at least d, then renumber from zero and apply a positive tilt. -/
def trim (s : ℝ) (a : ℕ → ℝ) (d : ℕ) (u : ℝ) : Input :=
  ⟨s+d, fun i => a (d+i)*u^i⟩

theorem trim_gap (s : ℝ) (a : ℕ → ℝ) (d i : ℕ) {u : ℝ} (hu : 0 < u) :
    gap (trim s a d u).offset (trim s a d u).values (i+1) = gap s a (d+i+1) := by
  simp only [gap, trim, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show d+(i+1) = d+i+1 by omega, show d+(i+1+1) = d+i+1+1 by omega]
  rw [show (i:ℝ)+1+(s+d)+1 = d+i+1+s+1 by ring]
  have hp : u^(i+1) ≠ 0 := (pow_pos hu _).ne'
  rw [mul_pow, show a (d+i)*u^i * (a (d+i+1+1) * u^(i+1+1)) =
      (a (d+i)*a (d+i+1+1)) * (u^(i+1))^2 by rw [pow_succ u (i+1), pow_succ]; ring,
      mul_div_mul_right _ _ (pow_ne_zero _ hp)]

theorem trim_controlled (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i) (hi : IntervalRow a)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) {d : ℕ} {u : ℝ} (hu : 0 < u)
    (h : ∀ k, d < k → 0 < a k → c < gap s a k) : Controlled c (trim s a d u) := by
  have hpos (i : ℕ) : 0 < (trim s a d u).values i ↔ 0 < a (d+i) :=
    mul_pos_iff_of_pos_right (pow_pos hu _)
  have hn (i : ℕ) : 0 ≤ (trim s a d u).values i := mul_nonneg (ha _) (pow_pos hu _).le
  have hw : IntervalRow (trim s a d u).values := by
    intro i j k h1 h2 hx hy
    exact (hpos j).mpr (hi (by omega) (by omega) ((hpos i).mp hx) ((hpos k).mp hy))
  have he : Strict (trim s a d u).offset c (trim s a d u).values := by
    intro i hx
    apply (gap_iff hx).mp
    rw [trim_gap s a d i hu]
    exact h _ (by omega) ((hpos (i+1)).mp hx)
  exact ⟨bound_of_strict (add_nonneg hs (Nat.cast_nonneg d)) hc hc1 hn hw he, he⟩

end Patterns.Conv
