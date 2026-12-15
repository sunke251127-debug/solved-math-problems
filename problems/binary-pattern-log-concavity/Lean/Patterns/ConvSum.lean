import Patterns.ConvCoefficients

/-! The coefficientwise bound implies ordinary convolution closure, including
arbitrary nonnegative shifts and both strictness statements. -/

noncomputable section
namespace Patterns.Conv
open Finset

def convolve (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), a i * b (n-i)

/-- There are at least two supported positions. -/
def Diverse (a : ℕ → ℝ) : Prop := ∃ i j, i < j ∧ 0 < a i ∧ 0 < a j

variable {a b : ℕ → ℝ} {s t c : ℝ}

theorem convolve_nn (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    0 ≤ convolve a b n :=
  sum_nonneg fun i _ => mul_nonneg (ha i) (hb _)

theorem convolve_pos_iff (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {n : ℕ} :
    0 < convolve a b n ↔ ∃ i j, i+j = n ∧ 0 < a i ∧ 0 < b j := by
  unfold convolve
  rw [sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (ha i) (hb (n-i)))]
  constructor
  · rintro ⟨i, hi, h⟩
    have e := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨i, n-i, by omega, pos_of_mul_pos_left h (hb _), pos_of_mul_pos_right h (ha _)⟩
  · rintro ⟨i, j, h, hi, hj⟩
    exact ⟨i, mem_range.mpr (by omega), by rw [show n-i = j by omega]; exact mul_pos hi hj⟩

private theorem between (h : IntervalRow a) {i j : ℕ} (hi : 0 < a i) (hj : 0 < a j)
    {k : ℕ} (h1 : min i j ≤ k) (h2 : k ≤ max i j) : 0 < a k := by
  rcases le_total i j with e|e
  · exact h (show i ≤ k by omega) (by omega) hi hj
  · exact h (show j ≤ k by omega) (by omega) hj hi

theorem convolve_interval (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (u : IntervalRow a) (v : IntervalRow b) : IntervalRow (convolve a b) := by
  intro l n m hln hnm hl hm
  obtain ⟨i,j,h₁,hi,hj⟩ := (convolve_pos_iff ha hb).mp hl
  obtain ⟨k,d,h₂,hk,hd⟩ := (convolve_pos_iff ha hb).mp hm
  let x := min (max i k) (n - min j d)
  apply (convolve_pos_iff ha hb).mpr
  exact ⟨x, n-x, by omega, between u hi hk (by omega) (by omega),
    between v hj hd (by omega) (by omega)⟩

private theorem adjacent (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (u : IntervalRow a) (v : IntervalRow b) (da : Diverse a) (db : Diverse b)
    {n : ℕ} (hl : 0 < convolve a b n) (hm : 0 < convolve a b (n+2)) :
    ∃ i j, i+j = n ∧ 0 < a i ∧ 0 < a (i+1) ∧ 0 < b j ∧ 0 < b (j+1) := by
  obtain ⟨i,j,h₁,hi,hj⟩ := (convolve_pos_iff ha hb).mp hl
  obtain ⟨k,d,h₂,hk,hd⟩ := (convolve_pos_iff ha hb).mp hm
  obtain ⟨p,q,hpq,hp,hq⟩ := da
  obtain ⟨r,w,hrw,hr,hw⟩ := db
  let x := max (min i p) (n+1-max d w)
  have hA : 0 < a (min i p) := by rw [min_def]; split <;> assumption
  have hB : 0 < a (max k q) := by rw [max_def]; split <;> assumption
  have hC : 0 < b (min j r) := by rw [min_def]; split <;> assumption
  have hD : 0 < b (max d w) := by rw [max_def]; split <;> assumption
  exact ⟨x,n-x, by omega, u (by omega) (by omega) hA hB, u (by omega) (by omega) hA hB,
    v (by omega) (by omega) hC hD, v (by omega) (by omega) hC hD⟩

theorem bracket_one (a b : ℕ → ℝ) (l d : ℕ) :
    bracket (paired a) (paired b) (fun _ => 1) (l+1) (d+1) =
    convolve a b l * convolve a b d := by
  unfold bracket convolve
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [paired, Nat.add_sub_cancel]
  ring

theorem slack_one (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ 1) (a b : ℕ → ℝ) (n : ℕ) :
    slack s t c (paired a) (paired b) (fun _ => 1) (n+1) =
    ((n:ℝ)+(s+t)+2-c) * defect (s+t) c (convolve a b) (n+1) := by
  have h : 0 < (n:ℝ)+(s+t)+2-c := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [slack, bracket_one, bracket_one, defect]
  push_cast
  field_simp
  ring

namespace Bound
variable (p : Bound s c a) (q : Bound t c b)
include p q

/-- Quantitative closure. The output defect dominates the convolution of
the two input defects at every index, including zero. -/
theorem defect_convolve (n : ℕ) :
    convolve (defect s c a) (defect t c b) n ≤ defect (s+t) c (convolve a b) n := by
  cases n with
  | zero =>
    apply le_of_eq
    simp [convolve, defect, mul_pow]
  | succ n =>
    have h : 0 < (n:ℝ)+(s+t)+2-c := by
      linarith [Nat.cast_nonneg (α := ℝ) n, p.shift, q.shift, p.one]
    apply le_of_mul_le_mul_left _ h
    have he := p.defect_test q (fun _ => 1) (fun _ => zero_le_one) (n+1)
    rw [slack_one p.shift q.shift p.one] at he
    simp only [mul_one, Nat.cast_add, Nat.cast_one] at he
    rw [show (n:ℝ)+(s+t)+2-c = n+1+s+t+1-c by ring] at *
    exact he

/-- Scaled log-concavity with an additive nonnegative shift is preserved
under convolution for every gap parameter between zero and one. -/
theorem convolve_bound : Bound (s+t) c (convolve a b) := by
  have hs := add_nonneg p.shift q.shift
  refine ⟨hs, p.gap, p.one, convolve_nn p.nn q.nn,
    convolve_interval p.nn q.nn p.interval q.interval, ?_⟩
  intro i
  exact (defect_nn_iff hs p.one _ i).mp
    ((convolve_nn p.defect_nn q.defect_nn _).trans (p.defect_convolve q _))

theorem strict_of_strict (ha : Strict s c a) (hb : Strict t c b) :
    Strict (s+t) c (convolve a b) := by
  intro n hn
  apply (defect_pos_iff (add_nonneg p.shift q.shift) p.one _ n).mp
  apply lt_of_lt_of_le _ (p.defect_convolve q _)
  obtain ⟨i,j,e,hi,hj⟩ := (convolve_pos_iff p.nn q.nn).mp hn
  exact (convolve_pos_iff p.defect_nn q.defect_nn).mpr
    ⟨i, j, e, ha.defect_pos p.shift p.one hi, hb.defect_pos q.shift q.one hj⟩

/-- In the open range of gap parameters, nontriviality alone forces
strictness at every supported positive position of the sum. -/
theorem strict_of_diverse (hc : 0 < c) (hc1 : c < 1)
    (ha : Diverse a) (hb : Diverse b) : Strict (s+t) c (convolve a b) := by
  intro n hn
  have h : 0 < (n:ℝ)+(s+t)+2-c := by
    linarith [Nat.cast_nonneg (α := ℝ) n, p.shift, q.shift]
  have hnn := convolve_nn p.nn q.nn
  rcases (hnn n).eq_or_lt with hl|hl
  · rw [← hl, zero_mul, mul_zero]
    exact mul_pos h (pow_pos hn _)
  rcases (hnn (n+2)).eq_or_lt with hr|hr
  · rw [← hr, mul_zero, mul_zero]
    exact mul_pos h (pow_pos hn _)
  obtain ⟨i,j,e,hi,hi',hj,hj'⟩ := adjacent p.nn q.nn p.interval q.interval ha hb hl hr
  have hodd := p.odd_strict q (fun _ => 1) (fun _ => zero_le_one) hc hc1
    hi hi' hj hj' zero_lt_one
  rw [e, slack_one p.shift q.shift p.one] at hodd
  exact (defect_pos_iff (add_nonneg p.shift q.shift) p.one _ n).mp
    (pos_of_mul_pos_right hodd h.le)

end Bound
end Patterns.Conv
