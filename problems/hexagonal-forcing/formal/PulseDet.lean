import Pulse26
import Mathlib.Tactic.LinearCombination

/-! Wronskians for the first two variations. On reflecting an
interior position the cross term changes by U(a)^2 F(n-2b). -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

def skew (a m : ℕ) := U a*F (m+1)-U (a+1)*F m

theorem skew_shift (a m : ℕ) : skew (a+1) (m+1)=skew a m := by
  simp only [skew,show m+1+1=m+2 from rfl,show a+1+1=a+2 from rfl,F_step m,U_step a]
  ring

theorem skew_cancel (i j d : ℕ) : skew (i+d) (j+d)=skew i j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc,← add_assoc j,skew_shift,ih]

theorem skew_positive (e : m≤a) : skew a m=U (a-m) := by
  have t := skew_cancel (a-m) 0 m
  rw [Nat.sub_add_cancel e,zero_add] at t
  rw [t,skew,show F 0=0 from rfl,show F (0+1)=1 from rfl]
  ring

theorem skew_negative (e : a<m) : skew a m<0 := by
  have t := skew_cancel 0 (m-a) a
  rw [Nat.sub_add_cancel e.le,zero_add] at t
  obtain ⟨j,l⟩ := Nat.exists_eq_succ_of_ne_zero (show m-a≠0 by omega)
  rw [t,l,skew,show F (j.succ+1)=26*F (j+1)-F j from F_step j,
    show U 0=1 from rfl,show U (0+1)=29 from rfl]
  rw [Nat.succ_eq_add_one j]
  have := F_size j
  omega

theorem skew_formula (a m d : ℕ) :
    U a*F (m+d)-U (a+d)*F m=skew a m*F d := by
  cases d with
  | zero => rw [Nat.add_zero,Nat.add_zero,show F 0=0 from rfl];ring
  | succ d => rw [F_add m d,U_add a d,skew];ring

theorem pulse_det (a d : ℕ) :
    U (a+d)^2-U a*U (a+d+d)=88*F d^2 := by
  cases d with
  | zero => rw [Nat.add_zero,show F 0=0 from rfl];ring
  | succ d =>
    have r := congrArg (fun x : ℤ => x*F (d+1)) (U_contrast a (d+1))
    dsimp only at r
    rw [U_add (a+(d+1)) d,pow_two]
    conv_lhs => lhs;lhs;rw [U_add a d]
    linarith only [r]

theorem pulse_swap (a d m : ℕ) :
    F (d+m)*U (a+d)-F d*U (a+d+m)=U a*F m := by
  have y := skew_formula (a+d) d m
  rw [skew_positive (by omega),Nat.add_sub_cancel] at y
  rw [mul_comm (F _),mul_comm (F d)]
  exact y

theorem cross_compare (a d m : ℕ) :
    U a^2*F (m+2*d) - U (a+d)^2*F m =
      U a*skew a m*F (2*d)-88*F d^2*F m := by
  have e := skew_formula a m (2*d)
  rw [two_mul,← add_assoc a] at e
  have r := pulse_det a d
  rw [two_mul]
  linear_combination U a*e - F m*r

end Hex.Honey.Radial
