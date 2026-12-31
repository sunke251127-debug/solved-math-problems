import Tight

/-! The target gaps give coarse estimates at every position including the critical one. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem tight_even (h : |e|≤scaleD (2*a+2) d)
    (z : 7623*q^2*d≤(w/10:ℝ)) (b : w≤147) : Tight (2*a+2) w e := by
  have u : Small a (w/10:ℝ) e := by
    rw [scaleD_even] at h
    exact h.trans (mul_le_mul_of_nonneg_right z (base_nonneg a))
  have p (t : ℕ) (l : 2*t+2≤2*a+2) : Small t (w/10:ℝ) e :=
    le_trans u (mul_le_mul_of_nonneg_left (base_bound (by omega : t≤a)) (by positivity))
  refine ⟨fun t j => (p t (by omega)).mono ?_,p⟩
  have y : (w:ℝ)≤147 := by exact_mod_cast b
  linarith only [y]

theorem tight_odd (h : |e|≤scaleD (2*a+1) d)
    (z : 7623*q*τ*d≤33) (b : 5≤w) : Tight (2*a+1) w e := by
  have u : Small a 33 e := by
    rw [scaleD_odd] at h
    exact h.trans (mul_le_mul_of_nonneg_right z (base_nonneg a))
  have p (t : ℕ) (l : 2*t+1≤2*a+1) : Small t 33 e :=
    le_trans u (mul_le_mul_of_nonneg_left (base_bound (by omega : t≤a)) (by norm_num))
  refine ⟨p,fun t j => (p (t+1) (by omega)).drop ?_⟩
  have y : 5≤(w:ℝ) := by exact_mod_cast b
  linarith only [y,qfine]

theorem tight_two (p : 0<n) (h : |e|≤scaleD n (distTwo n)) : Tight n 147 e := by
  rcases (show (∃ a, n=2*a+2) ∨ ∃ a, n=2*a+1 by
    by_cases x : n%2=0
    · exact .inl ⟨n/2-1,by omega⟩
    exact .inr ⟨n/2,by omega⟩) with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [distTwo,if_pos (by omega)] at h
    exact tight_even h (by norm_num;exact high_even.1) (by decide)
  rw [distTwo,if_neg (by omega)] at h
  exact tight_odd h (by norm_num;exact high_odd.1) (by decide)

theorem tight_three (p : 0<n) (h : |e|≤scaleD n (distThree n)) : Tight n 50 e := by
  rcases (show (∃ a, n=2*a+2) ∨ ∃ a, n=2*a+1 by
    by_cases x : n%2=0
    · exact .inl ⟨n/2-1,by omega⟩
    exact .inr ⟨n/2,by omega⟩) with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [distThree,if_pos (by omega)] at h
    exact tight_even h (by norm_num;linarith only [high_even.2]) (by decide)
  rw [distThree,if_neg (by omega)] at h
  exact tight_odd h (by norm_num;exact high_odd.2) (by decide)

end
end Hex.Honey.Low
