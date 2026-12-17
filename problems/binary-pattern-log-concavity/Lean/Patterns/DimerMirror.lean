import Patterns.DimerSlope

/-! A local condition for comparison with every symmetric pair of
translates. A discrete Wronskian at distance d is monotone in the base index. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def mirror (Z : Coeffs) (d i : ℕ) := Z (i-d)+Z (i+d)

def wronskian (Z : Coeffs) (d i : ℕ) :=
  Z (i+d)*Z (i+1)-Z (i+d+1)*Z i

variable {Z : Coeffs}

theorem wronskian_mono (hs : Precedes (mirror Z 1) Z) (d : ℕ) :
    Monotone (wronskian Z d) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := hs (i+1) (i+1+d) (by omega)
  rw [mirror,mirror,show i+1+d=i+d+1 by omega,Nat.add_sub_cancel,Nat.add_sub_cancel] at h
  unfold wronskian
  rw [show i+1+d=i+d+1 by omega]
  linarith only [h]

theorem mirror_adjacent (ho : Z 0=0) (hn : ∀ i, 0 ≤ Z i)
    (hs : Precedes (mirror Z 1) Z) (d i : ℕ) :
    mirror Z d (i+1)*Z i ≤ mirror Z d i*Z (i+1) := by
  unfold mirror
  rw [show i+1+d=i+d+1 by omega]
  rcases le_or_gt d i with h|h
  · have ht := wronskian_mono hs d (Nat.sub_le i d)
    unfold wronskian at ht
    rw [Nat.sub_add_cancel h] at ht
    rw [show i+1-d=i-d+1 by omega]
    linarith only [ht]
  · have ht := wronskian_mono hs d (Nat.zero_le i)
    unfold wronskian at ht
    rw [ho,zero_add] at ht
    rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h.le,ho]
    linarith only [ht,mul_nonneg (hn d) (hn 1)]

theorem from_adjacent {X : Coeffs} (hx : ∀ i, 0 ≤ X i) (hn : ∀ i, 0 ≤ Z i)
    (hm : Monotone Z) (hs : ∀ i, X (i+1)*Z i ≤ X i*Z (i+1)) :
    Precedes X Z := by
  intro i j hij
  rcases (hn i).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact mul_nonneg (hx _) (hn _)
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_of_mul_le_mul_left _ (h.trans_le (hm hij))
    linarith only [mul_le_mul_of_nonneg_left ih (hn (j+1)),
      mul_le_mul_of_nonneg_right (hs j) (hn i)]

theorem mirror_iff (ho : Z 0=0) (hm : Monotone Z) :
    (∀ d, Precedes (mirror Z d) Z) ↔ Precedes (mirror Z 1) Z := by
  refine ⟨fun h => h 1,?_⟩
  intro h d
  have hn : ∀ i, 0 ≤ Z i := fun i => ho ▸ hm (Nat.zero_le i)
  exact from_adjacent (fun i => add_nonneg (hn _) (hn _)) hn hm (mirror_adjacent ho hn h d)

end Patterns.Weighted.Dimer
