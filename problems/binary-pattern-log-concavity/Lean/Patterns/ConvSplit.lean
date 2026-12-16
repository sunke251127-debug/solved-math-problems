import Patterns.ConvSum

/-! A scalar flow from the splits of total n+1 to the splits of total n.
It is defined on the whole index range, even when some products vanish.
The zero and one boundary conditions refer to the actual support. -/

noncomputable section
open Finset
namespace Patterns.Conv

def EmptyBefore (a : ℕ → ℝ) (l : ℕ) : Prop := ∀ i < l, a i = 0

/-- Splitting an adjacent row. No sign condition on the splitting weights
is needed for the squares in the proof. -/
structure Split (a b : ℕ → ℝ) (n : ℕ) (r : ℝ) (p : ℕ → ℝ) : Prop where
  left : ∀ l ≤ n+1, EmptyBefore a l → p l = 0
  right : ∀ l ≤ n+1, EmptyBefore b (n+1-l) → p l = 1
  balance : ∀ i j : ℕ, i+j = n →
    p (i+1) * a (i+1) * b j + (1-p i) * a i * b (j+1) = r * a i * b j

variable {a b : ℕ → ℝ} {n : ℕ} {r : ℝ} {p : ℕ → ℝ}

private def part (a b : ℕ → ℝ) (n l : ℕ) : ℝ :=
  ∑ i ∈ range l, a i * b (n-i)

private theorem empty_part (l : ℕ) (h : EmptyBefore a l ∨ ∀ k, n+1-l ≤ k → b k = 0)
    (hl : l ≤ n+1) : part a b n l = 0 := by
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rcases h with e|e
  · rw [e i this, zero_mul]
  · rw [e (n-i) (by omega), mul_zero]

private theorem full_part (l : ℕ) (h : (∀ k, l ≤ k → a k = 0) ∨ EmptyBefore b (n+1-l))
    (hl : l ≤ n+1) : part a b n l = convolve a b n := by
  refine sum_subset (range_mono hl) ?_
  intro i hi hi'
  simp only [mem_range] at hi hi'
  rcases h with e|e
  · rw [e i (by omega), zero_mul]
  · rw [e (n-i) (by omega), mul_zero]

private theorem empty_of_gap (ha : ∀ i, 0 ≤ a i) (u : IntervalRow a)
    {l k : ℕ} (hl : a l = 0) (hlk : l ≤ k) (hk : a k ≠ 0) : EmptyBefore a (l+1) := by
  intro i hi
  by_contra h
  have hlt := u (show i ≤ l by omega) hlk (lt_of_le_of_ne (ha i) (Ne.symm h))
    (lt_of_le_of_ne (ha k) (Ne.symm hk))
  exact hlt.ne hl.symm

/-- Prefix imbalance. Its last admissible value equals the last entry of
the upper row, even when the upper row is identically zero. -/
private def flow (a b : ℕ → ℝ) (n : ℕ) (r : ℝ) (l : ℕ) :=
  r * part a b n l - part a b (n+1) l

private theorem flow_left (l : ℕ) (hl : l ≤ n+1) (e : EmptyBefore a l) :
    flow a b n r l = 0 := by
  rw [flow, empty_part l (Or.inl e) hl,
    empty_part l (Or.inl e) (show l ≤ n+1+1 by omega), mul_zero, sub_zero]

private theorem flow_right (hr : r * convolve a b n = convolve a b (n+1))
    (l : ℕ) (hl : l ≤ n+1) (h : (∀ k, l ≤ k → a k = 0) ∨ EmptyBefore b (n+1-l)) :
    flow a b n r l = a l * b (n+1-l) := by
  have he : part a b (n+1) (l+1) = convolve a b (n+1) := by
    apply full_part (l+1) _ (by omega)
    rcases h with e|e
    · exact Or.inl fun k hk => e k (by omega)
    · rw [show n+1+1-(l+1)=n+1-l by omega]
      exact Or.inr e
  rw [flow, full_part l h hl, hr, ← he, part, sum_range_succ, part]
  ring

private theorem flow_zero (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (u : IntervalRow a) (v : IntervalRow b)
    (hr : r * convolve a b n = convolve a b (n+1)) (l : ℕ) (hl : l ≤ n+1)
    (h : a l * b (n+1-l) = 0) : flow a b n r l = 0 := by
  rcases mul_eq_zero.mp h with e|e
  · by_cases h' : ∀ k, l ≤ k → a k = 0
    · exact (flow_right hr l hl (Or.inl h')).trans h
    push Not at h'
    obtain ⟨k,hk,hne⟩ := h'
    exact flow_left l hl fun i hi => empty_of_gap ha u e hk hne i (by omega)
  · by_cases h' : ∀ k, n+1-l ≤ k → b k = 0
    · rw [flow, empty_part l (Or.inr (fun k hk => h' k (by omega))) hl,
        empty_part l (Or.inr (fun k hk => h' k (by omega))) (show l ≤ n+1+1 by omega),
        mul_zero, sub_zero]
    push Not at h'
    obtain ⟨k,hk,hne⟩ := h'
    exact (flow_right hr l hl (Or.inr (fun i hi => empty_of_gap hb v e hk hne i
      (by omega)))).trans h

theorem exists_split (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (u : IntervalRow a) (v : IntervalRow b) (hn : 0 < convolve a b n)
    (hr : r * convolve a b n = convolve a b (n+1)) : ∃ p, Split a b n r p := by
  classical
  let p : ℕ → ℝ := fun l => if EmptyBefore a l then 0 else
    if EmptyBefore b (n+1-l) then 1 else flow a b n r l / (a l * b (n+1-l))
  have hf (l : ℕ) (hl : l ≤ n+1) : p l * a l * b (n+1-l) = flow a b n r l := by
    dsimp [p]
    split
    · rename_i e
      rw [flow_left l hl e, zero_mul, zero_mul]
    split
    · rename_i e
      rw [flow_right hr l hl (Or.inr e), one_mul]
    rw [mul_assoc]
    by_cases h : a l * b (n+1-l) = 0
    · rw [flow_zero ha hb u v hr l hl h, zero_div, zero_mul]
    exact div_mul_cancel₀ _ h
  refine ⟨p,fun l _ hl => if_pos hl,?_,?_⟩
  · intro l _ e
    obtain ⟨i,j,hij,hi,hj⟩ := (convolve_pos_iff ha hb).mp hn
    have hjl : n+1-l ≤ j := le_of_not_gt fun he => hj.ne' (e j he)
    have hne : ¬EmptyBefore a l := fun h => hi.ne' (h i (by omega))
    simp [p,hne,e]
  · intro i j hij
    have h₀ := hf i (by omega)
    have h₁ := hf (i+1) (by omega)
    rw [show n+1-i=j+1 by omega] at h₀
    rw [show n+1-(i+1)=j by omega] at h₁
    simp only [flow,part,sum_range_succ,show n-i=j by omega,show n+1-i=j+1 by omega] at h₀ h₁
    linarith only [h₁, h₀]

theorem Split.first (h : Split a b n r p) : p 0 = 0 :=
  h.left 0 (by omega) (fun i hi => by omega)

theorem Split.last (h : Split a b n r p) : p (n+1) = 1 :=
  h.right _ le_rfl (fun i hi => by omega)

end Patterns.Conv
