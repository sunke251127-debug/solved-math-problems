import SmallTerms

/-! A digit estimate uses integer units of one hundredth. All
rounding is a proved inequality in the real numbers. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {t i j a b c d n m : ℕ} {x y w z u v r s : ℝ} {p l : ℤ}

def Estimate (t : ℕ) (x : ℝ) (z : ℤ) (n : ℕ) :=
  Small t n (100*x-(z:ℝ)*q^t)

structure Weight (x : ℝ) (z n : ℕ) : Prop where
  pos : 0≤x
  close : |100*x-(z:ℝ)|≤1
  bound : 100*x≤78*((n:ℝ)-1)

theorem Estimate.change (h : Estimate t x p n) (e : y=x) : Estimate t y p n := e.symm ▸ h

theorem Estimate.add (h : Estimate t x p n) (g : Estimate t y l m) :
    Estimate t (x+y) (p+l) (n+m) := by
  unfold Estimate at *
  push_cast
  exact (h.add g).change (by ring)

theorem Estimate.sub (h : Estimate t x p n) (g : Estimate t y l m) :
    Estimate t (x-y) (p-l) (n+m) := by
  unfold Estimate at *
  push_cast
  exact (h.sub g).change (by ring)

theorem Estimate.off (h : Estimate t x p n) (g : Small t y z)
    (c : 100*y≤m) : Estimate t (x+z) p (n+m) := by
  unfold Estimate at *
  push_cast
  exact (h.add ((g.times (show (0:ℝ)≤100 by norm_num) le_rfl).mono c)).change (by ring)

theorem Estimate.at_zero (h : Estimate t x p n) (e : x=0) :
    -(n:ℤ)≤p ∧ p≤n := by
  subst x
  unfold Estimate Small at h
  rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (base_pos t)] at h
  have y := abs_le.mp ((mul_le_mul_iff_left₀ (base_pos t)).mp h)
  exact_mod_cast y

theorem Before.digit (h : Before t i j) :
    Small t q ((q^i-q^j)-(mark t i j:ℝ)*q^t) := by
  rcases h with rfl|⟨x,y⟩
  · simp only [mark,sub_self,Int.cast_zero,zero_mul,Small,abs_zero]
    exact mul_nonneg q_pos.le (base_nonneg t)
  have r (k : ℕ) (a : t≤k) :
      0≤q^k-(hit t k:ℝ)*q^t ∧ q^k-(hit t k:ℝ)*q^t≤q*q^t := by
    rcases a.eq_or_lt with rfl|a
    · simp [hit,mul_nonneg q_pos.le (base_nonneg t)]
    · simp [hit,a.ne,base_nonneg,base_drop a]
  have u := r i x
  have v := r j y
  rw [show (mark t i j:ℝ)=(hit t i:ℝ)-hit t j by simp [mark]]
  apply Small.of_bounds <;> linarith

theorem Before.scale (h : Before t i j) (w : Weight x a n) :
    Estimate t (x*(q^i-q^j)) (a*mark t i j) n := by
  have e := h.digit.times (mul_nonneg (by norm_num : (0:ℝ)≤100) w.pos) le_rfl
  have b : 100*x*q≤(n:ℝ)-1 := by
    have u := mul_le_mul_of_nonneg_left q_78 (show 0≤100*x from by linarith [w.pos])
    linarith [w.bound]
  have m : |(mark t i j:ℝ)|≤1 := abs_le.mpr (by exact_mod_cast mark_bounds t i j)
  have z : Small t 1 ((100*x-a)*(mark t i j:ℝ)*q^t) := by
    unfold Small
    rw [abs_mul,abs_mul,abs_of_pos (base_pos t)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul w.close m (abs_nonneg _) zero_le_one).trans
      (by norm_num)) (base_nonneg _)
  unfold Estimate
  push_cast
  exact ((e.add z).mono (by linarith)).change (by ring)

theorem Match.scale (h : Match t a b c d) (w : Weight x i n) :
    Estimate t (x*((q^a+q^b)-(q^c+q^d))) (i*hits t a b c d) (n+n) := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · rw [hits,mul_add]
    exact ((u.scale w).add (v.scale w)).change (by ring)
  rw [show (i:ℤ)*hits t a b c d=i*mark t a d+i*mark t b c by unfold hits mark;ring]
  exact ((u.scale w).add (v.scale w)).change (by ring)

end
end Hex.Honey.Low
