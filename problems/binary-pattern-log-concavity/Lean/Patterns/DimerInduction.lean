import Patterns.DimerMarked

/-! At each renewal the monomer term pays for the possible excess
of a dimer. The proof is coefficientwise and uses no division. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {p h : ℕ} {X Y : Coeffs}

theorem marked_monomer (hy : Marked p (h+1) Y) (n : ℕ) :
    6*(step p ⊛ moment (step p ⊛ Y)) n+(step p ⊛ step p ⊛ Y) n ≤
    ((h:ℝ)+2)*(6*(moment (step p) ⊛ step p ⊛ Y) n+(step p ⊛ step p ⊛ Y) n) := by
  have ht := hy.extend (step_kernel p).nn n
  rw [Nat.cast_add,Nat.cast_one] at ht
  rw [moment_product,Length.add_right,Pi.add_apply,Length.swap (step p) (moment (step p))]
  linarith only [ht]

theorem marked_domino (hx : Marked p h X) (hX : ∀ i, 0 ≤ X i) (n : ℕ) :
    6*(step p ⊛ moment (domino p ⊛ X)) n ≤
    ((h:ℝ)+2)*(6*(moment (step p) ⊛ domino p ⊛ X) n+(step p ⊛ domino p ⊛ X) n) +
      (6*(p:ℝ)-14)*(step p ⊛ domino p ⊛ X) n := by
  rw [moment_product,Length.add_right,Pi.add_apply]
  linarith only [hx.extend (domino_nn p) n,domino_excess p hX n]

theorem recover (hp : 3 ≤ p) (hX : ∀ i, 0 ≤ X i) (hl : ∀ i, (step p ⊛ X) i ≤ Y i)
    {z : ℝ} (hz : z ≤ 1) (n : ℕ) :
    z*((6*(p:ℝ)-14)*(step p ⊛ domino p ⊛ X) n) ≤ (step p ⊛ step p ⊛ Y) n := by
  have ht : 0 ≤ 6*(p:ℝ)-14 := by
    have : (3:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hn := (step_kernel p).nn
  have hq : ∀ i, ((6*(p:ℝ)-14) • domino p) i ≤ (step p ⊛ step p) i := replacement _ hp
  have hm := right_mono (left_mono hq hX) hn n
  rw [scale_product,right_scale,Length.assoc] at hm
  exact (mul_le_of_le_one_left
    (mul_nonneg ht (convolve_nn hn (convolve_nn (domino_nn p) hX) n)) hz).trans
      (hm.trans (right_mono (right_mono hl hn) hn n))

theorem Marked.next (hp : 3 ≤ p) (hx : Marked p h X) (hy : Marked p (h+1) Y)
    (hX : ∀ i, 0 ≤ X i) (hl : ∀ i, (step p ⊛ X) i ≤ Y i) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Marked p (h+2) (step p ⊛ Y+z • (domino p ⊛ X)) := by
  intro n
  simp only [Nat.cast_add,Nat.cast_ofNat,moment_add,moment_scale,Length.add_right,right_scale,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [marked_monomer hy n,mul_le_mul_of_nonneg_left (marked_domino hx hX n) hz,
    recover hp hX hl hz' n]

end Patterns.Weighted.Dimer
