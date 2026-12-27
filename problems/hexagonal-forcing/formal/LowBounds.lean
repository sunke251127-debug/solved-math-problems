import WeightValues

/-! Positive intervals used in comparisons of the three possible support sizes. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {t i j a b c d n m : ℕ} {x y w z u v r s : ℝ} {p l : ℤ}


structure Box (x u : ℝ) : Prop where
  left : 0≤x
  right : x≤u

theorem Box.mul (h : Box x u) (g : Box y v) : Box (x*y) (u*v) :=
  ⟨mul_nonneg h.left g.left,mul_le_mul h.right g.right g.left (h.left.trans h.right)⟩

theorem Box.add (h : Box x u) (g : Box y v) : Box (x+y) (u+v) :=
  ⟨add_nonneg h.left g.left,add_le_add h.right g.right⟩

theorem Box.mono (h : Box x u) (g : u≤v) : Box x v := ⟨h.left,h.right.trans g⟩

theorem Box.small (h : Box x u) (g : Box y u) : Small 0 u (x-y) := by
  apply Small.of_bounds <;> rw [pow_zero,mul_one] <;> linarith [h.left,h.right,g.left,g.right]

theorem full (a : ℕ) : Box (q^a) 1 := ⟨base_nonneg a,base_one a⟩
theorem mini (h : 0<a) : Box (q^a) (13/1000) := ⟨base_nonneg a,(base_tail h).trans qfine⟩
theorem tiny (h : 0<a) : Box (q^a) q := ⟨base_nonneg a,base_tail h⟩
theorem baseQ : Box q (13/1000) := ⟨q_pos.le,qfine⟩

theorem Box.scale (h : Box x u) (g : Small t v y) : Small t (u*v) (x*y) :=
  g.times h.left h.right

theorem Before.zero (i j : ℕ) : Before 0 i j := .inr ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem Before.finish (h : Before t a b) (s : a<t) : a=b := by
  unfold Before at h
  omega

theorem Before.prod (h : Before t a c) (g : Before t b d)
    (x : 0<a) (y : 0<b) (z : 0<c) (w : 0<d) :
    Small t q (q^a*q^b-q^c*q^d) :=
  Match.prod (.inl ⟨h,g⟩) x y z w

theorem power_pair (h : q^a+q^b=q^c+q^d) : Swap a b c d := by
  have state (t : ℕ) : Match t a b c d := by
    induction t with
    | zero => exact Match.zero _ _ _ _
    | succ t ih =>
      have e := (ih.scale (show Weight 1 100 3 by constructor <;> norm_num)).at_zero
        (by rw [h,sub_self,mul_zero])
      apply ih.more
      omega
  exact (state (a+b+1)).finish (by omega) (by omega)

theorem c0_min (n : ℕ) : 77≤c₀ n := by
  unfold c₀
  nlinarith [q_pos,base_nonneg n,mul_nonneg q_pos.le (base_nonneg n)]

theorem c1_min (n : ℕ) : 0≤c₁ n :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr q_lt.le)) (sub_nonneg.mpr (base_one n))

theorem c2_min (n : ℕ) : 0≤c₂ n := by
  unfold c₂
  have := q_pos
  have := base_pos n
  positivity

theorem boxA : Box A 40 := ⟨weightA.pos,by unfold A; linarith [q2.1,q_high]⟩
theorem boxR : Box R (1879/100) := ⟨weightR.pos,by unfold R; linarith [q_low]⟩
theorem boxK : Box K 36 := ⟨weightK.pos,by unfold K; linarith [q_high]⟩
theorem boxE : Box E 32 := by
  unfold E
  constructor <;> linarith [q2.1,q2.2,q_low,q_high]

theorem boxS : Box S 17 := by
  unfold S
  constructor <;> linarith [q_low,q_high]

theorem boxES : Box (E-S) 15 := by
  unfold E S
  constructor <;> linarith [q2.1,q2.2,q_low,q_high]

theorem boxSq : Box ((S-9)*q) 1 := by
  have p : Box (S-9) 8 := by unfold S;constructor <;> linarith [q_low,q_high]
  exact (p.mul baseQ).mono (by norm_num)

theorem box9 : Box (9*q) (12/100) := by constructor <;> linarith [q_pos,qfine]
theorem boxS_q : Box (S*q) (23/100) := (boxS.mul baseQ).mono (by norm_num)
theorem boxR_q : Box (R*q) (25/100) := (boxR.mul baseQ).mono (by norm_num)

end
end Hex.Honey.Low
