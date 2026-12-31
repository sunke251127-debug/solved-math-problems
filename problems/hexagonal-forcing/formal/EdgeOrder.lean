import EdgeBase

/-! At an occupied end the spacing has a factored form. Only two adjacent gap lengths can be extremal. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem base_strict (p : a<b) : q^b<q^a :=
  lt_of_le_of_lt (base_drop p) (by
    have z := mul_lt_mul_of_pos_right q_lt (base_pos a)
    rwa [one_mul] at z)

theorem point_diff (l : a+y=n) (k : b+j=n) (p : a<b) (r s : ℝ) :
    point r s a y-point r s b j=(s*q^a-r*q^j)*(1-q^(b-a)) := by
  rw [point,point,show y=j+(b-a) by omega,pow_add]
  have w : q^b=q^a*q^(b-a) := by rw [← pow_add,show a+(b-a)=b by omega]
  rw [w]
  ring

theorem Steep.outside (h : Steep r s) (l : a+y=n) (k : b+j=n) (p : a<b)
    (d : |point r s a y-point r s b j|≤line n r s) :
    a≤j := by
  by_contra! g
  have v : j≤slot n := by unfold slot;omega
  have w := mul_lt_mul_of_pos_left (base_strict g) h.tail
  have a₁ : (r-s)*q^(slot n)<r*q^j-s*q^a := by
    linarith only [w,mul_le_mul_of_nonneg_left (base_bound v) h.gap.le]
  have l₁ := mul_lt_mul_of_pos_right a₁ (sub_pos.mpr q_lt)
  have l₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left (base_tail (show 0<b-a by omega)) 1)
    (lt_trans (mul_pos h.gap (base_pos _)) a₁).le
  rw [point_diff l k p] at d
  linarith only [l₁,l₂,(abs_le.mp d).1,h.limit n]

theorem Steep.before (h : Steep r s) (l : a+y=n) (k : b+j=n) (p : a<b)
    (m : a<j) (d : |point r s a y-point r s b j|≤line n r s) :
    a=slot n := by
  by_contra g
  have v : a<slot n := by unfold slot at *;omega
  have z := mul_le_mul_of_nonneg_left (base_drop v) h.gap.le
  have z' := mul_lt_mul_of_pos_right h.more (base_pos a)
  have w := mul_le_mul_of_nonneg_left (base_drop m) h.top.le
  have a₁ : (r-s)*q^(slot n)<s*q^a-r*q^j := by linarith only [z,z',w]
  have l₁ := mul_lt_mul_of_pos_right a₁ (sub_pos.mpr q_lt)
  have l₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left (base_tail (show 0<b-a by omega)) 1)
    (lt_trans (mul_pos h.gap (base_pos _)) a₁).le
  rw [point_diff l k p] at d
  linarith only [l₁,l₂,(abs_le.mp d).2,h.limit n]

theorem Steep.equal_side (h : Steep r s) (l : a+y=n) (k : b+a=n) (p : a<b)
    (d : |point r s a y-point r s b a|≤line n r s) :
    a=slot n ∧ n%2=1 := by
  have z : a≤slot n := by unfold slot;omega
  have u := sub_pos.mpr q_lt
  have a₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left (base_tail (show 0<b-a by omega)) 1)
    (mul_pos h.gap (base_pos a)).le
  rw [point_diff l k p] at d
  have m : (r-s)*(1-q)*q^a≤line n r s := by linarith only [a₁,(abs_le.mp d).1]
  constructor
  · by_contra j
    have g := mul_lt_mul_of_pos_left (base_strict (show a<slot n by omega)) (mul_pos h.gap u)
    exact (not_lt_of_ge (m.trans (h.limit n))) g
  by_contra j
  rw [line,if_pos (by omega)] at m
  have b₁ := mul_le_mul_of_nonneg_left (base_bound z) (mul_pos h.gap u).le
  have b₂ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h.less u) (base_pos (slot n))
  linarith only [b₁,b₂,m]

theorem Steep.place (h : Steep r s) (l : a+y=n) (k : b+j=n) (p : a<b)
    (d : |point r s a y-point r s b j|≤line n r s) :
    a=slot n ∧ b=slot n+1 := by
  rcases (h.outside l k p d).eq_or_lt with rfl|g
  · have m := h.equal_side l k p d
    unfold slot at *
    omega
  have m := h.before l k p g d
  unfold slot at *
  omega

end
end Hex.Honey.Low
