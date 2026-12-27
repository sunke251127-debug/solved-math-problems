import SupportBox

/-! For two or three occupied sites, the two outer sites must be at the ends in any maximum. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem two_ends {a : ℕ} (f : 0<a) (g : 0<b)
    (w : 70≤head r u+head s u) (h : Limits r s u)
    (l : x+y+b=a) :
    spread r s u (q^x) (q^b) (q^y)≤spread r s u (q^0) (q^a) (q^0) := by
  by_cases both : x=0 ∧ y=0
  · rw [both.1,both.2,show b=a by omega]
  have m : head r u*q^x+head s u*q^y≤57 := by
    rcases (show 0<x ∨ 0<y by omega) with p|p
    · exact ((h.hx.mul (mini p)).add (h.hy.mul (full y))).right.trans (by norm_num)
    exact ((h.hx.mul (full x)).add (h.hy.mul (mini p))).right.trans (by norm_num)
  have p : 69≤spread r s u (q^0) (q^a) (q^0) := by
    rw [spread_extra,pow_zero,mul_one,mul_one]
    have t := h.rest 0 0 f
    rw [pow_zero] at t
    linarith only [w,t.left,(h.g.mul (mini f)).right]
  apply le_trans _ p
  rw [spread_extra]
  linarith only [m,(h.g.mul (mini g)).left,(h.rest x y g).right]

theorem pair_peak (ha : 0<a) (hb : 0<b) (l : n+2=a+b) :
    q^a+q^b≤q^1+q^(n+1) := by
  rcases (show a=1 ∨ b=1 ∨ 1<a ∧ 1<b by omega) with h|h|⟨p,r⟩
  · rw [h,show b=n+1 by omega]
  · rw [h,show a=n+1 by omega,add_comm]
  have v := mul_le_mul_of_nonneg_right qfine (base_nonneg 1)
  linarith only [base_drop p,base_drop r,v,base_pos 1,base_pos (n+1)]

theorem three_ends (ha : 0<a) (hb : 0<b) (l : n+2=x+y+a+b) :
    mix (q^x) (q^a) (q^b) (q^y)≤mix (q^0) (q^1) (q^(n+1)) (q^0) := by
  by_cases both : x=0 ∧ y=0
  · rw [both.1,both.2]
    have p : q^a*q^b=q^1*q^(n+1) := by rw [← pow_add,← pow_add,show a+b=1+(n+1) by omega]
    have h : 0<K-R-18*q+S*q := by
      unfold K R S
      linarith only [q_low,q_high,q2.2]
    have f := mul_le_mul_of_nonneg_left (pair_peak (n:=n) ha hb (by omega)) h.le
    simp only [mix,pow_zero,p]
    linarith only [f]
  have m : A*(q^x+q^y)≤41 := by
    rcases (show 0<x ∨ 0<y by omega) with p|p
    · exact (boxA.mul ((mini p).add (full y))).right.trans (by norm_num)
    exact (boxA.mul ((full x).add (mini p))).right.trans (by norm_num)
  have w : 70≤A*(q^0+q^0) := by
    rw [pow_zero]
    unfold A
    linarith only [q_low,q2.2]
  rw [mix_more,mix_more]
  have one : 0<(1:ℕ) := by decide
  linarith only [m,w,(less_box x y ha hb).left,(more_box x y ha hb).right,
    (less_box 0 0 one (Nat.succ_pos n)).right,(more_box 0 0 one (Nat.succ_pos n)).left]

end
end Hex.Honey.Low
