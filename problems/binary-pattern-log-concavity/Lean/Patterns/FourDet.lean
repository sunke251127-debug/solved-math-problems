import Patterns.FourCassini

/-! Evaluate the starting terms after removing pairs of rows.
The parity parameter j is the least possible delay at the center. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

open EdgePath.Law

variable {f : ℕ → ℝ}

theorem defect_even (hf : Ordered f) (h : ℕ) :
    w.z^(2*h)*f (2*h)*w.start (up f (2*h)) ≤ w.defect (2*h) f := by
  induction h generalizing f with
  | zero => simpa [up] using w.defect_zero hf
  | succ h ih =>
    have hh := (mul_le_mul_of_nonneg_left (ih (ordered_up hf 2)) (sq_nonneg w.z)).trans
      (w.defect_step hf (2*h))
    rw [show up (up f 2) (2*h)=up f (2*h+2) by ext; simp [up,Nat.add_assoc]] at hh
    rw [Nat.mul_succ,pow_add]
    unfold up at *
    linarith only [hh]

theorem defect_odd (hf : Ordered f) (h : ℕ) :
    -(w.z^(2*h+1))*f (2*h+2)*w.start (up f (2*h)) ≤ w.defect (2*h+1) f := by
  induction h generalizing f with
  | zero => simpa [up] using w.defect_one hf
  | succ h ih =>
    have hh := (mul_le_mul_of_nonneg_left (ih (ordered_up hf 2)) (sq_nonneg w.z)).trans
      (w.defect_step hf (2*h+1))
    rw [show up (up f 2) (2*h)=up f (2*h+2) by ext; simp [up,Nat.add_assoc]] at hh
    rw [Nat.mul_succ,show 2*h+2+1=2*h+1+2 by omega,pow_add w.z (2*h+1) 2]
    unfold up at *
    linarith only [hh]

def charge (j : ℕ) := w.z^j*(if w.e then 3-w.z else 1)

theorem charge_nn (j : ℕ) : 0 ≤ w.charge j := by
  unfold charge
  apply mul_nonneg (pow_nonneg w.hz _)
  split <;> linarith [w.hz']

theorem odd_bound (hf : Ordered f) (hn : ∀ i, 0 ≤ f i) (hd : Antitone f)
    (j : ℕ) (hj : Odd j) :
    -(w.charge j)*f j^2 ≤ w.defect (j+w.e.toNat-1) f := by
  obtain ⟨h,rfl⟩ := hj
  have ht := hf (2*h) (2*h+1) (by omega)
  have hl := hd (by omega : 2*h+1 ≤ 2*h+2)
  have hm := mul_le_mul_of_nonneg_left hl (hn (2*h+1))
  have hg := pow_le_pow_left₀ (hn _) hl 2
  have hp := pow_nonneg w.hz (2*h+1)
  cases he : w.e
  · have hh := w.defect_even hf h
    simp only [start,he,Bool.toNat_false,Nat.cast_zero,zero_mul,zero_sub,up,
      show 2+2*h=2*h+2 by omega] at hh
    simp only [charge,he,Bool.false_eq_true,ite_false,mul_one,Bool.toNat_false,
      add_zero,Nat.add_sub_cancel]
    rw [pow_succ] at hp ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left ht hp]
  · have hh := w.defect_odd hf h
    simp only [start,value_one,he,Bool.toNat_true,Nat.cast_one,one_mul,up,
      show 2+2*h=2*h+2 by omega,show 1+2*h=2*h+1 by omega,zero_add] at hh
    simp only [charge,he,ite_true,Bool.toNat_true,Nat.add_sub_cancel]
    have hh' := mul_le_mul_of_nonneg_left hg (mul_nonneg hp (sub_nonneg.mpr w.hz'))
    linarith only [hh,hh',mul_le_mul_of_nonneg_left ht hp,mul_le_mul_of_nonneg_left hm hp]

end Law

end Patterns.Four
