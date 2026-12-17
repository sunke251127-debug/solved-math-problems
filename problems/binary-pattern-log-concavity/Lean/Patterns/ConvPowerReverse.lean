import Patterns.ConvPower

/-! Reversal exchanges the two exponents. Capacities in the sharpness
statement are prescribed natural numbers and the lower shift is zero. -/

noncomputable section
namespace Patterns.Conv
open Finset

def reflect (m : ℕ) (a : ℕ → ℝ) (i : ℕ) := if i ≤ m then a (m-i) else 0

def PowerClosed (α β : ℝ) : Prop :=
  ∀ (m n : ℕ) (a b : ℕ → ℝ), Powers α β 0 m a → Powers α β 0 n b →
    Powers α β 0 (↑(m+n : ℕ)) (convolve a b)

variable {m n : ℕ} {α β : ℝ} {a b : ℕ → ℝ}

private theorem reflect_cap {i : ℕ} (h : reflect m a i ≠ 0) : i ≤ m := by
  by_contra hi
  simp [reflect,hi] at h

private theorem cast_cap (h : Powers α β 0 m a) {i : ℕ} (hi : a i ≠ 0) : i ≤ m := by
  exact_mod_cast h.cap i (lt_of_le_of_ne (h.nn i) (Ne.symm hi))

theorem Powers.reflect_twice (ha : Powers α β 0 m a) : reflect m (reflect m a) = a := by
  funext i
  by_cases hi : i ≤ m
  · simp [reflect,hi,Nat.sub_sub_self hi]
  have hz : a i = 0 := by
    by_contra h
    exact hi (cast_cap ha h)
  simp [reflect,hi,hz]

private theorem reflect_step {i : ℕ} (ha : Powers α β 0 m a)
    (hi : 0 < reflect m a i) (hj : 0 < reflect m a (i+1)) :
    reflect m a i * reflect m a (i+2) ≤
      (1-1/((i:ℝ)+0+2))^β * (1-1/((m:ℝ)-i))^α * reflect m a (i+1)^2 := by
  have h₀ := reflect_cap hi.ne'
  have h₁ := reflect_cap hj.ne'
  by_cases he : reflect m a (i+2) = 0
  · have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast h₁
    have := Nat.cast_nonneg (α := ℝ) i
    rw [he,mul_zero]
    apply mul_nonneg _ (sq_nonneg _)
    apply mul_nonneg <;> apply Real.rpow_nonneg <;>
      rw [sub_nonneg, div_le_iff₀ (by linarith)] <;> linarith
  have h₂ := reflect_cap he
  simp only [reflect,if_pos h₀,if_pos h₁,if_pos h₂] at he hj ⊢
  let j := m-(i+2)
  have h := ha.step j (lt_of_le_of_ne (ha.nn _) (Ne.symm he)) (by
    rw [show j+1=m-(i+1) by dsimp [j]; omega]
    exact hj)
  have eq : (j:ℝ)+i+2=m := by exact_mod_cast (show j+i+2=m by dsimp [j]; omega)
  rw [show j+2=m-i by dsimp [j]; omega, show j+1=m-(i+1) by dsimp [j]; omega,
    show (j:ℝ)+0+2=m-i by linarith, show (m:ℝ)-j=i+0+2 by linarith] at h
  rw [mul_comm (a (m-i)),mul_comm ((1-1/((i:ℝ)+0+2))^β)]
  exact h

theorem Powers.reverse (ha : Powers α β 0 m a) : Powers β α 0 m (reflect m a) := by
  refine ⟨le_rfl,?_,?_,?_,fun _ hi hj => reflect_step ha hi hj⟩
  · intro i
    unfold reflect
    split
    · exact ha.nn _
    · exact le_rfl
  · intro i j k hij hjk hi hk
    have h := reflect_cap hk.ne'
    simp only [reflect, if_pos (show i ≤ m by omega), if_pos (show j ≤ m by omega),
      if_pos h] at hi hk ⊢
    exact ha.interval (by omega) (by omega) hk hi
  · intro i hi
    exact_mod_cast reflect_cap hi.ne'

theorem reflect_convolve (ha : Powers α β 0 m a) (hb : Powers α β 0 n b) :
    convolve (reflect m a) (reflect n b) = reflect (m+n) (convolve a b) := by
  funext k
  rw [reflect]
  by_cases hk : k ≤ m+n
  · rw [if_pos hk,convolve,convolve]
    refine sum_bij_ne_zero (fun i _ _ => m-i) ?_ ?_ ?_ ?_
    · intro i hi e
      have := reflect_cap (mul_ne_zero_iff.mp e).2
      simp only [mem_range] at hi ⊢
      omega
    · intro i _ e j _ e' he
      have h₁ := reflect_cap (mul_ne_zero_iff.mp e).1
      have h₂ := reflect_cap (mul_ne_zero_iff.mp e').1
      change m-i = m-j at he
      omega
    · intro j hj e
      have h₁ := cast_cap ha (mul_ne_zero_iff.mp e).1
      have h₂ := cast_cap hb (mul_ne_zero_iff.mp e).2
      simp only [mem_range] at hj
      refine ⟨m-j,mem_range.mpr (by omega),?_,Nat.sub_sub_self h₁⟩
      rw [reflect,reflect,if_pos (by omega),if_pos (by omega),
        show m-(m-j)=j by omega, show n-(k-(m-j))=m+n-k-j by omega]
      exact e
    · intro i hi e
      have h₁ := reflect_cap (mul_ne_zero_iff.mp e).1
      have h₂ := reflect_cap (mul_ne_zero_iff.mp e).2
      simp only [mem_range] at hi
      rw [reflect, reflect, if_pos h₁, if_pos h₂, show n-(k-i)=m+n-k-(m-i) by omega]
  · rw [if_neg hk,convolve]
    apply sum_eq_zero
    intro i hi
    by_contra e
    have h₁ := reflect_cap (mul_ne_zero_iff.mp e).1
    have h₂ := reflect_cap (mul_ne_zero_iff.mp e).2
    omega

theorem PowerClosed.swap (h : PowerClosed α β) : PowerClosed β α := by
  intro m n a b ha hb
  have hh := (h m n _ _ ha.reverse hb.reverse).reverse
  rw [← reflect_convolve ha.reverse hb.reverse,ha.reflect_twice,hb.reflect_twice] at hh
  exact hh

end Patterns.Conv
