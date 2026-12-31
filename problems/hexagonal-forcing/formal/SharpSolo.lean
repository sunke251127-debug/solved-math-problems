import Nearest

/-! Only the central position and its neighbour can realize the least nonzero single-site spacing. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem jump_one (p : 2≤n) : (4*693*q)*jump n=scaleD n (distOne n) := by
  rcases (show (∃ a, n=2*a+2) ∨ ∃ a, n=2*a+3 by
    by_cases g : n%2=0
    · exact .inl ⟨n/2-1,by omega⟩
    exact .inr ⟨n/2-1,by omega⟩) with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [jump,show (2*a+2)/2-1=a by omega,show 2*a+2-(2*a+2)/2=a+1 by omega,pow_succ,
      distOne,if_pos (by omega),scaleD_even]
    push_cast
    linear_combination 4*693*q*q^a*q_square
  rw [jump,show (2*a+3)/2-1=a by omega,show 2*a+3-(2*a+3)/2=a+2 by omega,pow_add,
    distOne,if_neg (by omega),show 2*a+3=2*(a+1)+1 by omega,scaleD_odd,pow_succ]
  push_cast
  have z : (1-q^2)*(1-q)=9*τ*77*q := by
    rw [show 1-q^2=(1+q)*(1-q) by ring,tau_eq]
    linear_combination 9*τ*q_square
  linear_combination 4*693*q*q^a*z

theorem jump_place (l : x+y=n) (z : i+j=n) (p : x< i) (s : i≤j)
    (e : |q^x+q^y-(q^i+q^j)|≤jump n) : x=n/2-1 ∧ i=n/2 := by
  suffices h : x=n/2-1 by omega
  by_contra h
  have u : x<n/2-1 := by omega
  have v := base_bound (show n-n/2≤j by omega)
  have g := mul_lt_mul_of_pos_right (show q^(n/2-1)-q^(n-n/2)<q^x-q^j by linarith only [base_strict u,v])
    (sub_pos.mpr q_lt)
  have b := sub_le_sub_left (base_tail (show 0< i-x by omega)) 1
  have k := mul_le_mul_of_nonneg_left b
    (sub_nonneg.mpr (base_bound (by omega : x≤j)))
  rw [power_diff l z p,jump] at e
  linarith only [(abs_le.mp e).2,g,k]

theorem solo_diff (l : (solo x d y).length=n+1) (z : (solo i d j).length=n+1) :
    excess (solo x d y)-excess (solo i d j)=
      8*charge d*693*q*(q^x+q^y-(q^i+q^j)) := by
  rw [solo_form,solo_form,l,z]
  ring

theorem sharp_middle (p : 2≤n) :
    |excess (central n 1)-excess (neighbour n)|=scaleD n (distOne n) := by
  rw [abs_sub_comm,neighbour,central,solo_diff (n:=n)
    (by rw [solo_len];omega) (central_length _ _),jump_attained p,
    show 8*charge 1*693*q=4*693*q by norm_num [charge],← jump_one p]
  exact abs_of_pos (mul_pos (by have := q_pos;positivity) (jump_pos p))

theorem solo_touch (p : 2≤n) (l : (solo x d y).length=n+1) (z : (solo i d j).length=n+1)
    (w : d=2 ∨ d=3)
    (e : |excess (solo x d y)-excess (solo i d j)|≤scaleD n (stepSize n d)) :
    excess (solo x d y)=excess (solo i d j) := by
  rw [← sub_eq_zero,solo_diff l z]
  rw [solo_diff l z] at e
  rw [solo_len] at l z
  rcases w with rfl|rfl
  · have h := tight_two (by omega) e
    have f := tight_powers (r:=8*charge 2*693*q)
      (by norm_num [charge];linarith [q_low]) (by norm_num [charge];linarith [q_low])
      p (by omega) (by omega) h
    rw [f,sub_self,mul_zero]
  have h := tight_three (by omega) e
  have f := tight_powers (r:=8*charge 3*693*q)
    (by norm_num [charge];linarith [q_low]) (by norm_num [charge];linarith [q_low])
    p (by omega) (by omega) h
  rw [f,sub_self,mul_zero]

end
end Hex.Honey.Low
