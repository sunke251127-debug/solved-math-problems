import TouchWords

/-! Convert distances back to natural numbers. The common power of two is exact. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

def stepValue (n t : ℕ) := 4^(n-1)*2^t*stepSize n t

theorem step_pos (n : ℕ) (p : 1≤t) (z : t≤3) : 0<stepValue n t := by
  have v : 0<stepSize n t := by
    rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl <;>
      simp only [stepSize,distOne,distTwo,distThree] <;> split <;> decide
  exact Nat.mul_pos (by positivity) v

def apart (x y : ℕ) := x-y+(y-x)

theorem apart_flip (x y : ℕ) : apart x y=apart y x := by unfold apart;omega
theorem apart_pos : 0<apart x y ↔ x≠y := by unfold apart;omega

theorem cast_distance (x y : ℕ) : (apart x y : ℝ)=|(x:ℝ)-y| := by
  rcases le_total x y with p|p
  · rw [show apart x y=y-x by unfold apart;omega,Nat.cast_sub p,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast p))]
  rw [show apart x y=x-y by unfold apart;omega,Nat.cast_sub p,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast p))]

theorem scaled_dist (p : 1≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=t) (v : L.sum=t) (k : ℕ) :
    4^(n-1)*2^t*|excess W-excess L|=
      7623*τ^(n+2)*(apart (readout k W k) (readout k L k):ℝ) := by
  have a : W≠[] := by intro a;rw [a,List.length_nil] at l;omega
  have h := congrArg abs (compare_scale a (l.trans z.symm) (u.trans v.symm) k)
  have g := tau_pos
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<4^W.length*2^W.sum),
    abs_mul (16*7623*τ^(W.length+1)),abs_of_pos (by positivity : 0<16*7623*τ^(W.length+1)),
    l,u,show (4:ℝ)^(n+1)=4^(n-1)*16 by
      rw [show n+1=n-1+2 by omega,pow_add];ring] at h
  rw [cast_distance]
  linarith only [h]

theorem step_iff (p : 1≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=t) (v : L.sum=t) (k : ℕ) :
    apart (readout k W k) (readout k L k)≤stepValue n t ↔
      |excess W-excess L|≤scaleD n (stepSize n t) := by
  have a : (0:ℝ)<4^(n-1)*2^t := by positivity
  have b : 0<7623*τ^(n+2) := by have := tau_pos;positivity
  rw [← mul_le_mul_iff_right₀ a,scaled_dist p l z u v k,scaleD,
    show (4:ℝ)^(n-1)*2^t*(7623*τ^(n+2)*stepSize n t)=
      7623*τ^(n+2)*(stepValue n t:ℝ) by unfold stepValue;push_cast;ring,
    mul_le_mul_iff_right₀ b,Nat.cast_le]

theorem Pick.attains (w : Pick n t W L) (p : 3≤n) (k : ℕ) :
    apart (readout k W k) (readout k L k)=stepValue n t := by
  obtain ⟨l,z,u,v⟩ := w.legal p
  have d := scaled_dist (by omega) l z u v k
  rw [w.distance p,scaleD] at d
  have b : 0<7623*τ^(n+2) := by have := tau_pos;positivity
  apply Nat.cast_injective (R:=ℝ)
  apply mul_left_cancel₀ b.ne'
  rw [← d,stepValue]
  push_cast
  ring

end
end Hex.Honey.Low
