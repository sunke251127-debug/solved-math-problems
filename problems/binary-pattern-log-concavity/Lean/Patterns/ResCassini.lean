import Patterns.PathDiagonal
import Patterns.PathOdd

/-! The boundary term at the cancelled mass determinant. The ordinary sign
of the odd determinant can reverse, but its size is controlled by one difference. -/

noncomputable section
namespace Patterns.EdgePath
open Finset Law

/-- A monomer costs one tile. The first dimer has weight one and every
other dimer has weight two. -/
def balanced : Law true := ⟨2,1,by norm_num,by norm_num,le_rfl⟩

namespace Balanced

theorem even_nonneg (h : ℕ) (f : ℕ → ℝ) (hf : Ordered f) (hd : Antitone f)
    (hn : ∀ i, 0 ≤ f i) : 0 ≤ balanced.defect (2*h+1) f := by
  apply le_trans _ (balanced.even_defect h f hf)
  apply mul_nonneg (pow_nonneg balanced.hz _)
  change 0 ≤ (1:ℝ)^2*f (h+1)^2 + (1-2)*f (h+1)*f (h+2)
  nlinarith only [mul_le_mul_of_nonneg_left (hd (show h+1 ≤ h+2 by omega)) (hn (h+1))]

private theorem seed_bound (f : ℕ → ℝ) (hf : Ordered f) :
    -2*f 2*(f 1-f 2) ≤ balanced.defect 2 f := by
  have h := balanced.value_minor 2 f (fun i => f (i+1)) hf
  have hz : balanced.z = 2 := rfl
  have hc : balanced.c = 1 := rfl
  simp only [defect, Nat.reduceAdd, value_step, value_two, value_one, hz, hc] at h ⊢
  linear_combination h + 2 * hf 1 2 (by decide)

theorem odd_defect (h : ℕ) (f : ℕ → ℝ) (hf : Ordered f) :
    -2*((2:ℝ)^h)^2*f (h+2)*(f (h+1)-f (h+2)) ≤ balanced.defect (2*h+2) f := by
  induction h generalizing f with
  | zero => simpa using seed_bound f hf
  | succ h ih =>
    have h' := ih (fun i => f (i+1)) (fun i j hij => hf (i+1) (j+1) (by omega))
    rw [show 2*(h+1)+2=2*h+1+1+2 by omega]
    apply le_trans _ (balanced.drop_two (2*h+1) f hf)
    have hz : balanced.z = 2 := rfl
    rw [hz, pow_succ]
    convert mul_le_mul_of_nonneg_left h' (sq_nonneg (2:ℝ)) using 1
    ring

theorem minimal_term (h n s : ℕ) :
    2^h*((h:ℝ)+3)*test n s (h+2) ≤ balanced.entry n (2*h+3) s := by
  have hv : balanced.tile (2*h+3) (h+2) = 2^h*((h:ℝ)+3) := by
    rw [first_odd, show balanced.c=1 by rfl, show balanced.z=2 by rfl]
    ring
  rw [← hv]
  exact single_le_sum (f := fun i => balanced.tile (2*h+3) i * test n s i)
    (fun i _ => mul_nonneg (balanced.tile_nn _ _) (test_nn _ _ i))
    (mem_range.mpr (show h+2 < 2*h+3+1 by omega))

end Balanced

end Patterns.EdgePath
