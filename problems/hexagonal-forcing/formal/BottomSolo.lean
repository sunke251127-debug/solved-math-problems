import BottomScale

/-! The one-site contribution is smallest in the centre and largest at the ends. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}

theorem centre_pair (l : x+y=n) :
    q^(n/2)+q^(n-n/2)≤q^x+q^y := by
  rcases (show x<n/2 ∨ y<n/2 ∨ x=n/2 ∧ y=n-n/2 ∨ x=n-n/2 ∧ y=n/2 by omega)
    with h|h|⟨p,r⟩|⟨p,r⟩
  · have w := mul_le_mul_of_nonneg_right qfine (base_nonneg x)
    have h' : x<n-n/2 := by omega
    linarith only [base_drop h,base_drop h',w,base_pos x,base_pos y]
  · have w := mul_le_mul_of_nonneg_right qfine (base_nonneg y)
    have h' : y<n-n/2 := by omega
    linarith only [base_drop h,base_drop h',w,base_pos x,base_pos y]
  · rw [p,r]
  rw [p,r,add_comm]

theorem outer_pair (l : x+y=n) :
    q^x+q^y≤q^0+q^n := by
  rcases Nat.eq_zero_or_pos x with h|h
  · rw [h,show y=n by omega]
  rcases Nat.eq_zero_or_pos y with p|p
  · rw [p,show x=n by omega,add_comm]
  rw [pow_zero]
  linarith only [base_tail h,base_tail p,qfine,base_pos n]

def central (n r : ℕ) := solo (n/2) r (n-n/2)

theorem central_length (n r : ℕ) : (central n r).length=n+1 := by rw [central,solo_len];omega

theorem central_sum (n r : ℕ) : (central n r).sum=r := by simp [central,solo,run_sum]

theorem solo_min (p : 0<d) (l : (solo x d y).length=n+1) :
    excess (central n d)≤excess (solo x d y) := by
  have a : x+y=n := by rw [solo_len] at l;omega
  have b : 0<693*q := by have := q_pos;positivity
  have c : 0<8*charge d := by have := charge_pos p;positivity
  have h := central_length n d
  unfold central at *
  rw [solo_form,solo_form,l,h]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (centre_pair a) b.le)) c.le

theorem solo_max (p : 0<d) (l : (solo x d y).length=n+1) :
    excess (solo x d y)≤excess (solo 0 d n) := by
  have a : x+y=n := by rw [solo_len] at l;omega
  have b : 0<693*q := by have := q_pos;positivity
  have c : 0<8*charge d := by have := charge_pos p;positivity
  rw [solo_form,solo_form,l,solo_len,zero_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (outer_pair a) b.le)) c.le

end
end Hex.Honey.Low
