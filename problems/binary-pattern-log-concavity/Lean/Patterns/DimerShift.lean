import Patterns.DimerOrder

/-! Shift comparisons by renewal. All smoothing uses only the
order of a row and its strict prefix sum, even at the empty row. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} (m : Model Z) (p c : ℕ)

def Ordered (j : ℕ) := Precedes (tiles m p c j) (unitPart ⊛ tiles m p c j)

theorem tiles_zero (i : ℕ) : tiles m p c (i+1) 0=0 := by
  cases i with
  | zero => simp [tiles,convolve,edge_zero]
  | succ i => simp [tiles,convolve,(step_kernel p).zero,(domino_kernel p).zero]

theorem ordered_start : Ordered m p c 0 := by
  unfold Ordered
  rw [tiles]
  cases c with
  | zero =>
    intro i j hij
    rcases eq_or_lt_of_le hij with h|h
    · subst j; exact le_rfl
    rw [show parts unitPart 0 j=0 by simp [parts,show j ≠ 0 by omega],zero_mul]
    exact mul_nonneg (free_nn _ _) (convolve_nn unit_kernel.nn (free_nn _) _)
  | succ c => exact (free_leg c).1.prefix (free_nn _)

theorem ordered_step {j : ℕ} (hp : Ordered m p c j) :
    Kernel (step p ⊛ tiles m p c j) := by
  rw [step,Length.assoc]
  exact (capped_kernel p).product (prefix_kernel hp (tiles_nn m p c j))

theorem initial_order (hb : m.boundary ≤ 1) :
    Precedes (step p ⊛ tiles m p c 0) (delay (tiles m p c 1) 1) := by
  rw [tiles,tiles,← delay_product _ _ _ (edge_zero p _)]
  exact with_free (start_shift p m.hb hb) c

theorem next_order (i : ℕ) (ho : Ordered m p c (i+1))
    (ht : Precedes (step p ⊛ tiles m p c (i+1)) (delay (domino p ⊛ tiles m p c i) 1)) :
    Precedes (step p ⊛ tiles m p c (i+1)) (delay (tiles m p c (i+2)) 1) := by
  rw [tiles]
  exact mix_right ((ordered_step m p c ho).to_delay 1) ht m.hz

theorem domino_order (hb : m.boundary ≤ 1) (i : ℕ)
    (ho : ∀ t < i, Ordered m p c t) (hi : Ordered m p c i) :
    Precedes (step p ⊛ tiles m p c (i+1)) (delay (domino p ⊛ tiles m p c i) 1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hd := double_precedes p hi (tiles_nn m p c i)
    cases i with
    | zero =>
      have he := single_precedes p hi (tiles_nn m p c 0)
      rw [show tiles m p c (0+1)=Avoid.edge p m.boundary ⊛ tiles m p c 0 by rw [tiles,tiles],Avoid.edge,Length.add_left,scale_product,Length.add_right,right_scale]
      exact mix_left hd he m.hb
    | succ i =>
      have ht : Precedes (step p ⊛ tiles m p c i) (delay (tiles m p c (i+1)) 1) := by
        cases i with
        | zero => exact initial_order m p c hb
        | succ i =>
          exact next_order m p c i (ho _ (by omega))
            (ih i (by omega) (fun t _ => ho t (by omega)) (ho i (by omega)))
      have hk := ht.product (domino_kernel p)
      rw [delay_product _ _ _ (tiles_zero m p c i),Length.comm _ (domino p),
        Length.comm _ (domino p)] at hk
      rw [tiles,Length.add_right,right_scale,Length.swap (step p) (domino p)]
      exact mix_left hd hk m.hz

theorem shift (hb : m.boundary ≤ 1) (i : ℕ)
    (ho : ∀ t ≤ i, Ordered m p c t) :
    Precedes (step p ⊛ tiles m p c i) (delay (tiles m p c (i+1)) 1) := by
  cases i with
  | zero => exact initial_order m p c hb
  | succ i =>
    exact next_order m p c i (ho _ le_rfl)
      (domino_order m p c hb i (fun t _ => ho t (by omega)) (ho _ (by omega)))

end Patterns.Weighted.Dimer
