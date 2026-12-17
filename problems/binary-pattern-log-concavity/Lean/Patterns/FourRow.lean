import Patterns.FourNewton
import Patterns.FourDet

/-! The binomial transform of the delay row is the reversed and
translated continuant with the remaining free binomial factors. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

open EdgePath.Law

def entry (n r s : ℕ) := w.value r (test n s)

theorem entry_nn (n r s : ℕ) : 0 ≤ w.entry n r s := w.value_nn _ (test_nn n s)

theorem entry_range (n r s : ℕ) (hs : 1 ≤ s) (hp : 0 < w.entry n r s) :
    r-w.e.toNat+s ≤ n := by
  by_contra! h
  have he : w.entry n r s=0 := by
    unfold entry value
    apply sum_eq_zero
    intro i _
    by_cases hi : i < r-w.e.toNat
    · rw [w.off (.inl hi),zero_mul]
    simp [test,Nat.choose_eq_zero_of_lt (show n-i < s by omega)]
  exact hp.ne' he

theorem entry_minor (n r s : ℕ) :
    w.entry n r s * w.entry n (r+1) (s+1) ≤
      w.entry n r (s+1) * w.entry n (r+1) s := by
  apply w.value_minor
  intro i j hij
  unfold test
  have h : (n-i).choose s * (n-j).choose (s+1) ≤
      (n-i).choose (s+1) * (n-j).choose s := by
    apply Nat.le_of_mul_le_mul_right (c:=s+1) _ (by omega)
    rw [Nat.mul_assoc, Nat.choose_succ_right_eq,
      Nat.mul_comm ((n-i).choose (s+1)) _, Nat.mul_assoc, Nat.choose_succ_right_eq]
    nlinarith only [Nat.mul_le_mul_left ((n-i).choose s * (n-j).choose s)
      (show n-j-s ≤ n-i-s by omega)]
  exact_mod_cast h

private theorem up_test (n s a : ℕ) : up (test n s) a=test (n-a) s := by
  funext i
  simp [up,test,Nat.sub_sub,Nat.add_comm a i]

theorem entry_step (n r s : ℕ) :
    w.entry n (r+2) s=w.entry (n-1) (r+1) s+w.entry (n-2) (r+1) s+
      w.z*w.entry (n-2) r s := by
  unfold entry
  rw [value_step,up_test,up_test]

theorem row_coeff (n r s : ℕ) (hn : 2*r ≤ n) :
    w.entry n r s=((1+X)^(n-2*r)*w.G r).coeff s := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    match r with
    | 0 => simp [entry,value_zero,G,coeff_one_add_X_pow,test]
    | 1 =>
      have he : (1+X)^(n-2*1)*w.G 1=(1+X)^(n-1)+(1+X)^(n-2)+
          C (w.e.toNat:ℝ)*(1+X)^n := by
        rw [G,show n-1=n-2+1 by omega,pow_succ]
        have hh : (1+X:ℝ[X])^n=(1+X)^(n-2)*(1+X)^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
        rw [hh]
        norm_num
        ring
      rw [he,coeff_add,coeff_add,coeff_C_mul,entry,value_one]
      simp only [coeff_one_add_X_pow,test,Nat.sub_zero]
    | j+2 =>
      rw [w.entry_step,ih (j+1) (by omega) (n-1) (by omega),
        ih (j+1) (by omega) (n-2) (by omega),ih j (by omega) (n-2) (by omega),
        ← coeff_C_mul,← coeff_add,← coeff_add]
      congr 1
      let a := n-2*(j+2)
      rw [show n-1-2*(j+1)=a+1 by unfold a; omega,
        show n-2-2*(j+1)=a by unfold a; omega,show n-2-2*j=a+2 by unfold a; omega,
        pow_succ _ a,pow_add _ a 2,G]
      unfold a
      ring

theorem certificate (n r : ℕ) (hn : 2*r ≤ n) :
    Powers 1 1 0 ((n-2*r+3*w.depth r/2:ℕ):ℝ) (w.entry n r) := by
  rw [show w.entry n r=((1+X)^(n-2*r)*w.G r).coeff by
    funext s; exact w.row_coeff _ _ _ hn]
  exact (Good.binomial _).mul (w.good_G _)

end Law

end Patterns.Four
