import Patterns.ManyRootsWalk

/-!
# Two adjacent coefficient ratios and a lower bound

Only Pascal's identity and a two-step quotient of binomial
coefficients are needed. The growth estimate is intentionally
loose enough to use the same argument at every width.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots

variable {n j T e : ℕ}

def pick (n k : ℕ) := (n.choose k : ℝ)

theorem pick_pos (h : T ≤ n) : 0 < pick n T := by
  unfold pick
  exact_mod_cast Nat.choose_pos h

theorem step_pick (h : j ≤ n) :
    pick n (j+1)*((j:ℝ)+1) = pick n j*((n:ℝ)-j) := by
  have ht := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_succ_right_eq n j)
  simpa only [pick,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using ht

theorem two_step (h : j+2 ≤ n) :
    pick n (j+2)*(((j:ℝ)+1)*((j:ℝ)+2)) =
      pick n j*(((n:ℝ)-j)*((n:ℝ)-j-1)) := by
  have hh := step_pick (n:=n) (j:=j+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hh
  calc
    _ = pick n (j+1+1)*(((j:ℝ)+1)+1)*((j:ℝ)+1) := by ring
    _ = pick n (j+1)*((n:ℝ)-((j:ℝ)+1))*((j:ℝ)+1) := by rw [hh]
    _ = pick n (j+1)*((j:ℝ)+1)*((n:ℝ)-j-1) := by ring
    _ = _ := by rw [step_pick (by omega : j ≤ n)]; ring

theorem lower_ratio (hT : 2 ≤ T) :
    pick (T+e) (T-2)*(((e:ℝ)+1)*((e:ℝ)+2)) =
      pick (T+e) T*((T:ℝ)*((T:ℝ)-1)) := by
  have h := two_step (n:=T+e) (j:=T-2) (by omega)
  rw [Nat.sub_add_cancel hT,Nat.cast_sub hT,Nat.cast_ofNat,Nat.cast_add] at h
  rw [show ((e:ℝ)+1)*((e:ℝ)+2) = (((T:ℝ)+e)-((T:ℝ)-2))*(((T:ℝ)+e)-((T:ℝ)-2)-1) by ring,
    ← h]
  ring

theorem upper_ratio (he : 2 ≤ e) :
    pick (T+e) (T+2)*(((T:ℝ)+1)*((T:ℝ)+2)) =
      pick (T+e) T*((e:ℝ)*((e:ℝ)-1)) := by
  rw [two_step (by omega : T+2 ≤ T+e),Nat.cast_add]
  ring

theorem large_choose (hT : 22 ≤ T) (he : 4 ≤ e) :
    100*T ≤ (T+e).choose (T-2) := by
  apply le_trans _ (Nat.choose_le_choose (T-2) (by omega : T+4 ≤ T+e))
  rw [Nat.choose_symm_of_eq_add (by omega : T+4=T-2+6)]
  induction T,hT using Nat.le_induction with
  | base =>
    rw [← bin_eq]
    decide
  | succ T ht ih =>
    have h : 100 ≤ (22+4).choose 5 := by rw [← bin_eq]; decide
    have hu := h.trans (Nat.choose_le_choose 5 (by omega : 22+4 ≤ T+4))
    rw [show T+1+4=T+4+1 by omega,Nat.choose_succ_succ' (T+4) 5]
    change 100*T ≤ (T+4).choose (5+1) at ih
    omega

theorem hundred {b : ℕ} (hT : 22 ≤ T) (he : 4 ≤ e) (hb : b ≤ T) :
    100*(b:ℝ) ≤ pick (T+e) (T-2) := by
  unfold pick
  exact_mod_cast (Nat.mul_le_mul_left 100 hb).trans (large_choose hT he)

end Patterns.Weighted.ManyRoots
