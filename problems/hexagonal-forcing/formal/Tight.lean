import BottomAtlas

/-! Scale-relative bounds for near pairs. The last two comparisons have different tolerances. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem Small.neg (h : Small t r u) : Small t r (-u) := by
  unfold Small at *
  rwa [abs_neg]

theorem Small.drop (h : Small (t+1) r u) (b : r*q≤s) : Small t s u := by
  unfold Small at *
  rw [pow_succ,mul_comm (q^t),← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right b (base_nonneg t))

theorem Estimate.close {v : ℤ} (h : Estimate t u v n) (p : Small t r u) (c : 100*r≤m) :
    -((n:ℤ)+m)≤v ∧ v≤(n:ℤ)+m := by
  have z := (h.off p.neg c).at_zero (by ring)
  push_cast at z
  exact z

structure Tight (n w : ℕ) (e : ℝ) : Prop where
  wide : ∀ t, 2*t+1≤n → Small t 33 e
  tip : ∀ t, 2*t+2≤n → Small t (w/10:ℝ) e

theorem Tight.change (h : Tight n w e) (p : f=e) : Tight n w f := p.symm ▸ h

theorem Tight.flip (h : Tight n w (e-f)) : Tight n w (f-e) := by
  rw [← neg_sub]
  exact ⟨fun _ u => (h.wide _ u).neg,fun _ u => (h.tip _ u).neg⟩

theorem Tight.early (h : Tight n w e) (p : 2*t+3≤n) : Small t (43/100) e :=
  (h.wide (t+1) (by omega)).drop (by linarith only [qfine])

theorem Tight.zero (h : Tight n w e) (p : 3≤n) : |e|≤1 := by
  have u := (h.early (t:=0) (by omega)).mono (s:=1) (by norm_num)
  simpa [Small] using u

theorem Tight.little (h : Tight n 50 e) (p : 2*t+4≤n) : Small t (1/10) e :=
  (h.tip (t+1) (by omega)).drop (by norm_num;linarith only [qfine])

def scaleD (n d : ℕ) := 7623*τ^(n+2)*(d:ℝ)
def distOne (n : ℕ) : ℕ := if n%2=0 then 28 else 252
def distTwo (n : ℕ) : ℕ := if n%2=0 then 12 else 2
def distThree (n : ℕ) : ℕ := if n%2=0 then 4 else 3

theorem scaleD_even (a d : ℕ) : scaleD (2*a+2) d = 7623*q^2*d*q^a := by
  rw [scaleD,show 2*a+2+2=2*a+2*2 by omega,pow_add,pow_mul,pow_mul,tau_sq]
  ring

theorem scaleD_odd (a d : ℕ) : scaleD (2*a+1) d = 7623*q*τ*d*q^a := by
  rw [scaleD,show 2*a+1+2=2*a+(2+1) by omega,pow_add,pow_mul,pow_succ τ 2,tau_sq]
  ring

theorem high_even : 7623*q^2*12≤147/10 ∧ 7623*q^2*4≤50/10 := by
  have p := mul_le_mul q_high q_high q_pos.le (by norm_num)
  constructor <;> linarith only [p]

theorem high_odd : 7623*q*τ*2≤33 ∧ 7623*q*τ*3≤33 := by
  have w : τ≤113/1000 := by unfold τ;linarith only [q_high]
  have p := mul_le_mul q_high w tau_pos.le (by norm_num)
  constructor <;> linarith only [p]

end
end Hex.Honey.Low
