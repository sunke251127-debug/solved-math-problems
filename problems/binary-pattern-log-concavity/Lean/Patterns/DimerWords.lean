import Patterns.DimerRatio

/-! Length-normalised total positivity for all four literal
word statistics. The smaller length can be outside the support of the
higher score. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

variable (w : Family)

def span (n : ℕ) := n-w.offset+1

def normalized (n k : ℕ) := w.words n k/(w.span n:ℝ)^k

theorem span_pos (n : ℕ) : (0:ℝ) < w.span n := by unfold span; positivity

theorem span_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : w.span m < w.span n := by
  unfold span offset
  split <;> omega

theorem literal_boundary : w.model.boundary=0 ∨ w.model.boundary=1 := by
  simp only [model]; split <;> simp

theorem normalized_pos (n k : ℕ) :
    0 < w.normalized n k ↔ 0 < w.words n k := by
  rw [normalized]
  exact div_pos_iff_of_pos_right (pow_pos (w.span_pos n) _)

theorem normalized_nn (hp : 3 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) :
    0 ≤ w.normalized n k :=
  div_nonneg (LongRow.words_support w (by omega) n k hn).1 (pow_pos (w.span_pos n) _).le

theorem adjacent_growth (hp : 3 ≤ w.a+w.b) (m n k : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < w.words m k) (hy : 0 < w.words n (k+1)) :
    (w.span n:ℝ)*w.words n k*w.words m (k+1) <
      (w.span m:ℝ)*w.words m k*w.words n (k+1) := by
  have hn : 1 ≤ n := by omega
  have hu : 0 < w.words n k := by
    have ht := (LongRow.words_support w (by omega) m k hm).2.mp hx
    exact (LongRow.words_support w (by omega) n k hn).2.mpr (by omega)
  rw [Dimer.words _ _ _ hm] at hx
  rw [Dimer.words _ _ _ hn] at hu hy
  have he : k+1+w.model.rowShift=k+w.model.rowShift+1 := by omega
  rw [he] at hy
  rw [Dimer.words w n k hn,Dimer.words w m _ hm,Dimer.words w m k hm,
    Dimer.words w n (k+1) hn,he]
  exact tiles_ratio _ _ _ _ hp w.literal_boundary (by rw [word_slots]; omega)
    hx hu hy (w.span_lt hm hmn)

theorem adjacent_normalized (hp : 3 ≤ w.a+w.b) (m n k : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < w.words m k) (hy : 0 < w.words n (k+1)) :
    w.normalized n k*w.normalized m (k+1) <
      w.normalized m k*w.normalized n (k+1) := by
  have h1 := w.span_pos m
  have h2 := w.span_pos n
  unfold normalized
  simp only [pow_succ]
  field_simp
  linarith only [w.adjacent_growth hp m n k hm hmn hx hy]

theorem lift_strict (hp : 3 ≤ w.a+w.b) (M : ℕ → ℕ → ℝ)
    (nn : ∀ n k, 1 ≤ n → 0 ≤ M n k)
    (pos : ∀ n k, 1 ≤ n → (0 < M n k ↔ 0 < w.words n k))
    (step : ∀ m n k, 1 ≤ m → m < n → 0 < w.words m k → 0 < w.words n (k+1) →
      M n k*M m (k+1) < M m k*M n (k+1)) (m n k l : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l)
    (hx : 0 < w.words m k) (hy : 0 < w.words n l) :
    M n k*M m l < M m k*M n l := by
  have hn : 1 ≤ n := by omega
  have hg := LongRow.words_support w (by omega)
  induction l,hkl using Nat.le_induction with
  | base => exact step m n k hm hmn hx hy
  | succ l hl ih =>
    rcases (hg m (l+1) hm).1.eq_or_lt with h|h
    · rw [show M m (l+1)=0 by
        exact le_antisymm (le_of_not_gt fun hh => (pos _ _ hm).mp hh |>.ne h) (nn _ _ hm),mul_zero]
      exact mul_pos ((pos _ _ (by omega)).mpr hx) ((pos _ _ (by omega)).mpr hy)
    have hml := (hg m l hm).2.mpr (by have := (hg m (l+1) hm).2.mp h; omega)
    have hnl := (hg n l hn).2.mpr (by have := (hg n (l+1) hn).2.mp hy; omega)
    have hh := step m n l hm hmn hml hy
    apply lt_of_mul_lt_mul_left _ (nn m l hm)
    linarith only [mul_lt_mul_of_pos_right (ih hnl) ((pos _ _ (by omega)).mpr h),
      mul_lt_mul_of_pos_left hh ((pos _ _ (by omega)).mpr hx)]

theorem lift_tp (hp : 3 ≤ w.a+w.b) (M : ℕ → ℕ → ℝ)
    (nn : ∀ n k, 1 ≤ n → 0 ≤ M n k)
    (pos : ∀ n k, 1 ≤ n → (0 < M n k ↔ 0 < w.words n k))
    (step : ∀ m n k, 1 ≤ m → m < n → 0 < w.words m k → 0 < w.words n (k+1) →
      M n k*M m (k+1) < M m k*M n (k+1)) (m n k l : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l) :
    M n k*M m l ≤ M m k*M n l ∧
    (M n k*M m l < M m k*M n l ↔
     0 < w.words m k ∧ 0 < w.words n l) := by
  have hn : 1 ≤ n := by omega
  have hg := LongRow.words_support w (by omega)
  by_cases h : 0 < w.words m k ∧ 0 < w.words n l
  · have ht := w.lift_strict hp M nn pos step m n k l hm hmn hkl h.1 h.2
    exact ⟨ht.le,iff_of_true ht h⟩
  have he : M m l=0 := by
    have hh : w.words m l=0 := by
      apply le_antisymm _ (hg m l hm).1
      by_contra! hv
      have := (hg m l hm).2.mp hv
      exact h ⟨(hg m k hm).2.mpr (by omega),(hg n l hn).2.mpr (by omega)⟩
    exact le_antisymm (le_of_not_gt fun ht => ((pos _ _ hm).mp ht).ne' hh) (nn _ _ hm)
  rw [he,mul_zero]
  refine ⟨mul_nonneg (nn _ _ hm) (nn _ _ hn),
    fun ht => ?_,fun hh => (h hh).elim⟩
  exact ⟨(pos _ _ (by omega)).mp (pos_of_mul_pos_left ht (nn _ _ hn)),
    (pos _ _ (by omega)).mp (pos_of_mul_pos_right ht (nn _ _ hm))⟩

theorem normalized_strict (hp : 3 ≤ w.a+w.b) (m n k l : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l)
    (hx : 0 < w.words m k) (hy : 0 < w.words n l) :
    w.normalized n k*w.normalized m l < w.normalized m k*w.normalized n l :=
  w.lift_strict hp w.normalized (w.normalized_nn hp) (fun n k _ => w.normalized_pos n k)
    (w.adjacent_normalized hp) m n k l hm hmn hkl hx hy

theorem normalized_tp (hp : 3 ≤ w.a+w.b) (m n k l : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l) :
    w.normalized n k*w.normalized m l ≤ w.normalized m k*w.normalized n l ∧
    (w.normalized n k*w.normalized m l < w.normalized m k*w.normalized n l ↔
     0 < w.words m k ∧ 0 < w.words n l) :=
  w.lift_tp hp w.normalized (w.normalized_nn hp) (fun n k _ => w.normalized_pos n k)
    (w.adjacent_normalized hp) m n k l hm hmn hkl

end Patterns.Weighted.Family
