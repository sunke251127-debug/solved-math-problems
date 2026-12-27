import TightLimit

/-! The separation of two powers at fixed total exponent is sharp at the two central pairs. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

def jump (n : ℕ) := (q^(n/2-1)-q^(n-n/2))*(1-q)

theorem jump_large (p : 2≤n) : (97/100)*q^(n/2-1)≤jump n := by
  have w : 0<1-q := sub_pos.mpr q_lt
  have h := base_drop (show n/2-1<n-n/2 by omega)
  have k : 97/100≤(1-q)*(1-q) := by linarith only [qfine,q2.1]
  have z := mul_le_mul_of_nonneg_right k (base_nonneg (n/2-1))
  have r := mul_le_mul_of_nonneg_right h w.le
  unfold jump
  linarith only [r,z]

theorem jump_pos (p : 2≤n) : 0<jump n :=
  lt_of_lt_of_le (mul_pos (by norm_num) (base_pos _)) (jump_large p)

theorem power_diff (l : x+y=n) (z : i+j=n) (p : x< i) :
    q^x+q^y-(q^i+q^j)=(q^x-q^j)*(1-q^(i-x)) := by
  rw [show y=j+(i-x) by omega,pow_add]
  have w : q^i=q^x*q^(i-x) := by rw [← pow_add,show x+(i-x)=i by omega]
  rw [w]
  ring

theorem jump_lower (l : x+y=n) (z : i+j=n) (p : x< i) (s : i≤j) :
    jump n≤q^x+q^y-(q^i+q^j) := by
  rw [power_diff l z p,jump]
  have a : x≤n/2-1 := by omega
  have b : n-n/2≤j := by omega
  exact mul_le_mul (sub_le_sub (base_bound a) (base_bound b))
    (sub_le_sub_left (base_tail (by omega : 0< i-x)) 1)
    (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr (base_bound (by omega)))

theorem jump_order (l : x+y=n) (z : i+j=n) (h : x≤y) (s : i≤j) :
    q^x+q^y=q^i+q^j ∨ jump n≤|q^x+q^y-(q^i+q^j)| := by
  rcases lt_trichotomy x i with v|rfl|v
  · exact .inr ((jump_lower l z v s).trans (le_abs_self _))
  · exact .inl (by rw [show y=j by omega])
  rw [abs_sub_comm]
  exact .inr ((jump_lower z l v h).trans (le_abs_self _))

theorem jump_all (l : x+y=n) (z : i+j=n) :
    q^x+q^y=q^i+q^j ∨ jump n≤|q^x+q^y-(q^i+q^j)| := by
  rcases le_total x y with h|h <;> rcases le_total i j with s|s
  · exact jump_order l z h s
  · rw [add_comm (q^i)]
    exact jump_order l (by omega) h s
  · rw [add_comm (q^x)]
    exact jump_order (by omega) z h s
  rw [add_comm (q^x),add_comm (q^i)]
  exact jump_order (by omega) (by omega) h s

theorem jump_attained (p : 2≤n) :
    q^(n/2-1)+q^(n-n/2+1)-(q^(n/2)+q^(n-n/2))=jump n := by
  rw [power_diff (n:=n) (by omega) (by omega) (by omega),
    show n/2-(n/2-1)=1 by omega,pow_one,jump]

theorem tight_powers (f : 0<r) (b : (w/10:ℝ)<r*(97/100)) (p : 2≤n)
    (l : x+y=n) (z : i+j=n) (e : Tight n w (r*(q^x+q^y-(q^i+q^j)))) :
    q^x+q^y=q^i+q^j := by
  rcases jump_all l z with g|g
  · exact g
  have k := e.tip (n/2-1) (by omega)
  unfold Small at k
  rw [abs_mul,abs_of_pos f] at k
  have t := mul_le_mul_of_nonneg_left ((jump_large p).trans g) f.le
  linarith only [t,k,mul_lt_mul_of_pos_right b (base_pos (n/2-1))]

end
end Hex.Honey.Low
