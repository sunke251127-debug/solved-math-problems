import TightLimit

/-! The two boundary weights and the two exact spacing constants. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

def highW (s u : ℝ) := head s u+gap u*q
def lowW (s u : ℝ) := tail s u-gap u

def slot (n : ℕ) := (n-1)/2

def line (n : ℕ) (r s : ℝ) :=
  if n%2=0 then (s-r*q)*(1-q)*q^(slot n) else (r-s)*(1-q)*q^(slot n)

def point (r s : ℝ) (a y : ℕ) := s*q^a+r*q^y

structure Steep (r s : ℝ) : Prop where
  top : 0<r
  tail : 0<s
  gap : 0<r-s
  less : s-r*q<r-s
  more : (r-s)*q<s-r*q

theorem Steep.jump (h : Steep r s) : 0<s-r*q :=
  lt_trans (mul_pos h.gap q_pos) h.more

theorem Steep.limit (h : Steep r s) (n : ℕ) : line n r s≤(r-s)*(1-q)*q^(slot n) := by
  rw [line]
  split
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.less.le (sub_nonneg.mpr q_lt.le)) (base_nonneg _)
  exact le_rfl

theorem q_square : (1-q)^2=77*q := by linarith only [q_root]

theorem step_top (s u : ℝ) : highW s u-lowW s u=11*u*(1-q^2) := by
  unfold highW lowW head tail gap
  ring

theorem step_tail (s u : ℝ) : lowW s u-highW s u*q=99*(7*s-8*u)*q*(1-q) := by
  unfold highW lowW head tail gap
  linear_combination -10*u*(1-q)*q_root

theorem high_factor (s u : ℝ) : (highW s u-lowW s u)*(1-q)=7623*q*τ*u := by
  rw [step_top,show 1-q^2=(1+q)*(1-q) by ring,tau_eq]
  linear_combination 99*u*τ*q_square

theorem low_factor (s u : ℝ) : (lowW s u-highW s u*q)*(1-q)=7623*q^2*(7*s-8*u) := by
  rw [step_tail]
  linear_combination 99*(7*s-8*u)*q*q_square

theorem line_even (t : ℕ) (r s : ℝ) :
    line (2*t+2) r s=(s-r*q)*(1-q)*q^t := by
  rw [line,if_pos (by omega),slot,show (2*t+2-1)/2=t by omega]

theorem line_odd (t : ℕ) (r s : ℝ) :
    line (2*t+1) r s=(r-s)*(1-q)*q^t := by
  rw [line,if_neg (by omega),slot,show (2*t+1-1)/2=t by omega]

theorem end_diff (h : a+y=b+j) :
    spread r s u (q^0) (q^a) (q^y)-spread r s u (q^0) (q^b) (q^j)=
    point (highW s u) (lowW s u) a y-point (highW s u) (lowW s u) b j := by
  have p : q^a*q^y=q^b*q^j := by rw [← pow_add,← pow_add,h]
  simp only [spread,pow_zero,point,highW,lowW,p]
  ring

end
end Hex.Honey.Low
