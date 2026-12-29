import BottomSolo
import BottomEnds

/-! Optimal placement for the high end of the range of bottom coefficients. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}

def peak (n : ℕ) : ℕ → List ℕ
  | 0 => central n 0
  | 1 => solo 0 1 n
  | 2 => duo 0 1 (n-1) 1 0
  | _+3 => if n=1 then duo 0 2 0 1 0 else trio 0 0 (n-2) 0

theorem peak_length (h : 0<n) (p : t≤3) : (peak n t).length=n+1 := by
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
  · exact central_length _ _
  · rw [peak,solo_len,zero_add]
  · rw [peak,duo_len];omega
  rw [peak]
  split
  · rw [duo_len];omega
  rw [trio_len];omega

theorem peak_sum (n : ℕ) (p : t≤3) : (peak n t).sum=t := by
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
  · exact central_sum _ _
  · simp [peak,solo,run_sum]
  · simp [peak,duo,solo,run_sum]
  rw [peak];split <;> simp [trio,duo,solo,run_sum]

theorem split_max (l : (duo x 1 a 1 y).length=n+1) :
    excess (duo x 1 a 1 y)≤excess (peak n 2) := by
  have j := l
  rw [duo_len] at j
  have h := peak_length (n:=n) (by omega) (show 2≤(3:ℕ) by decide)
  rw [peak] at h ⊢
  rw [split_form,split_form,h,l]
  apply add_le_add le_rfl
  apply two_ends (by omega) (by omega) _ limits42 (by omega)
  unfold head
  linarith only [q_low,q2.2]

theorem trio_max (l : (trio x a b y).length=n+1) :
    excess (trio x a b y)≤excess (peak n 3) := by
  have j := l
  rw [trio_len] at j
  have h := peak_length (n:=n) (by omega) (show 3≤(3:ℕ) by decide)
  rw [peak,if_neg (show n≠1 by omega)] at h ⊢
  rw [trio_form,trio_form,h,l]
  exact add_le_add le_rfl (three_ends (by omega) (by omega) (by omega))

theorem double_max (l : (duo x 2 a 1 y).length=n+1) :
    excess (duo x 2 a 1 y)≤excess (peak n 3) := by
  have j := l
  rw [duo_len] at j
  have h := peak_length (n:=n) (by omega) (show 3≤(3:ℕ) by decide)
  rw [peak] at h ⊢
  by_cases w : n=1
  · rw [if_pos w]
    rw [show x=0 by omega,show y=0 by omega,show a=0 by omega]
  rw [if_neg w] at h ⊢
  exact (double_trio (l.trans h.symm)).le

end
end Hex.Honey.Low
