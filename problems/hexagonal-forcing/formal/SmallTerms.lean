import FirstDigit

/-! Explicit bounds for the tail after peeling one digit. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {t i j a b c d n m : ℕ} {x y w z u v r s : ℝ} {p l : ℤ}

theorem base_pos (i : ℕ) : 0<q^i := pow_pos q_pos _
theorem base_nonneg (i : ℕ) : 0≤q^i := (base_pos _).le
theorem base_bound (h : j ≤ i) : q^i≤q^j :=
  pow_le_pow_of_le_one q_pos.le q_lt.le h
theorem base_drop (h : t<i) : q^i≤q*q^t := by
  rw [mul_comm,← pow_succ]
  exact base_bound h

theorem base_one (i : ℕ) : q^i≤1 := pow_le_one₀ q_pos.le q_lt.le
theorem base_tail (h : 0<i) : q^i≤q := by simpa using base_bound (j:=1) h

def Small (t : ℕ) (r x : ℝ) : Prop := |x|≤r*q^t

theorem Small.of_bounds (a : -(r*q^t)≤x) (b : x≤r*q^t) : Small t r x := abs_le.mpr ⟨a,b⟩
theorem Small.bounds (h : Small t r x) : -(r*q^t)≤x ∧ x≤r*q^t := abs_le.mp h
theorem Small.mono (h : Small t r x) (p : r≤s) : Small t s x :=
  le_trans h (mul_le_mul_of_nonneg_right p (base_nonneg t))

theorem Small.add (h : Small t r x) (g : Small t s y) : Small t (r+s) (x+y) := by
  unfold Small at *
  rw [add_mul]
  exact (abs_add_le x y).trans (add_le_add h g)

theorem Small.sub (h : Small t r x) (g : Small t s y) : Small t (r+s) (x-y) := by
  unfold Small at *
  rw [add_mul]
  exact (abs_sub x y).trans (add_le_add h g)

theorem Small.times (h : Small t r x) (u : 0≤y) (a : y≤z) : Small t (z*r) (y*x) := by
  unfold Small at *
  rw [abs_mul,abs_of_nonneg u,mul_assoc]
  exact mul_le_mul a h (abs_nonneg _) (u.trans a)

theorem Small.change (h : Small t r x) (e : y=x) : Small t r y := e.symm ▸ h

theorem Small.near {M : ℝ} (h : Small t r (x-y)) (d : Small t s (u-v))
    (a : 0≤x) (b : x≤M) (c : 0≤v) (e : v≤z) : Small t (M*s+z*r) (x*u-y*v) :=
  ((d.times a b).add (h.times c e)).change (by ring)

theorem Before.short (h : Before (t+1) i j) : Small t q (q^i-q^j) := by
  rcases h with rfl|⟨a,b⟩
  · rw [sub_self]
    exact (show Small t 0 0 by simp [Small]).mono q_pos.le
  have x := base_drop (t:=t) a
  have y := base_drop (t:=t) b
  exact Small.of_bounds (by linarith [base_nonneg i]) (by linarith [base_nonneg j])

theorem Before.diff (h : Before t i j) : Small t 1 (q^i-q^j) := by
  apply Small.of_bounds <;> rw [one_mul] <;> rcases h with rfl|⟨a,b⟩
  · linarith [base_nonneg t]
  · linarith [base_nonneg i,base_bound b]
  · linarith [base_nonneg t]
  · linarith [base_nonneg j,base_bound a]

theorem Match.diff (h : Match t a b c d) : Small t 2 (q^a+q^b-(q^c+q^d)) := by
  rcases h with ⟨x,y⟩|⟨x,y⟩ <;>
    exact ((x.diff.add y.diff).mono (s:=2) (by norm_num)).change (by ring)

theorem Match.prod (h : Match t a b c d) (x : 0<a) (y : 0<b) (z : 0<c) (w : 0<d) :
    Small t q (q^a*q^b-q^c*q^d) := by
  rw [← pow_add,← pow_add]
  exact (h.product x y z w).short

end
end Hex.Honey.Low
