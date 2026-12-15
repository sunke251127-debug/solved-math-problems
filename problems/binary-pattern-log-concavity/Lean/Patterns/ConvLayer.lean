import Patterns.ConvProfile

/-! Central layers of symmetric products. Factoring out a positive
equality profile leaves an ordinary log-concave sequence. -/

noncomputable section
namespace Patterns.Conv

/-- A symmetric array nondecreasing towards each anti-diagonal's center. -/
structure Balanced (x : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ x i j
  swap : ∀ i j, x i j = x j i
  step : ∀ i j, i ≤ j → x i (j+1) ≤ x (i+1) j

/-- Remove the outer constant layer and translate both indices. -/
def peel (x : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  x (i+1) (j+1) - x 0 (i+j+2)

/-- The jump from layer p-1 to layer p on the anti-diagonal of sum 2p+d. -/
def layer (x : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => x 0 d
  | p+1, d => x (p+1) (p+1+d) - x p (p+d+2)

theorem layer_succ (x : ℕ → ℕ → ℝ) (p d : ℕ) :
    layer x (p+1) d = layer (peel x) p d := by
  cases p with
  | zero => simp only [layer, peel, zero_add, show 1+d = d+1 by omega]
  | succ p =>
    simp only [layer, peel]
    rw [show p+1+(p+1+d)+2 = p+(p+d+2)+2 by omega,
      show p+1+(1:ℕ)+d = p+1+d+1 by omega, show p+1+d+2 = p+d+2+1 by omega]
    ring

namespace Balanced
variable {x : ℕ → ℕ → ℝ} (b : Balanced x)
include b

private theorem outer_le (i j : ℕ) (h : i ≤ j) : x 0 (i+j) ≤ x i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j = i+(j+1) by omega]
    exact (ih (j+1) (by omega)).trans (b.step i j (by omega))

theorem outer (i j : ℕ) : x 0 (i+j) ≤ x i j := by
  rcases le_total i j with e|e
  · exact b.outer_le i j e
  · rw [Nat.add_comm, b.swap i j]
    exact b.outer_le j i e

theorem peeled : Balanced (peel x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [peel, show i+j+2 = i+1+(j+1) by omega]
    exact sub_nonneg.mpr (b.outer _ _)
  · intro i j
    rw [peel, peel, b.swap (i+1) (j+1), Nat.add_comm i j]
  · intro i j h
    rw [peel, peel, show i+(j+1)+2 = i+1+j+2 by omega]
    exact sub_le_sub (b.step (i+1) (j+1) (Nat.succ_le_succ h)) le_rfl

theorem layer_nn (p d : ℕ) : 0 ≤ layer x p d := by
  induction p generalizing x with
  | zero => exact b.nn 0 d
  | succ p ih =>
    rw [layer_succ]
    exact ih b.peeled

theorem odd_layer {i : ℕ} (hi : 0 < x i (i+1)) :
    ∃ p ≤ i, 0 < layer x p (2*(i-p)+1) := by
  induction i generalizing x with
  | zero => exact ⟨0, le_rfl, hi⟩
  | succ i ih =>
    rcases (b.nn 0 (i+(i+1)+2)).eq_or_lt with e|e
    · have h : 0 < peel x i (i+1) := by
        rw [peel, ← e, sub_zero]
        exact hi
      obtain ⟨p, hp, hpos⟩ := ih b.peeled h
      exact ⟨p+1, by omega, by rw [layer_succ, Nat.add_sub_add_right]; exact hpos⟩
    · exact ⟨0, by omega, by rw [layer, show 2*(i+1-0)+1 = i+(i+1)+2 by omega]; exact e⟩

end Balanced
end Patterns.Conv
