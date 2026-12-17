import Patterns.SwitchRat
import Patterns.LowRoot

/-! A normalized odd-column root of score at least three cannot satisfy
any quadratic equation over the rationals. The second real root would give
another zero of the same odd-column equation. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Switch Low

private theorem pol_lower (j : ℕ) : (j:ℝ) ≤ pol 1 j := by
  have aux (k : ℕ) : 1 ≤ pol 1 k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 | 1 => simp [pol]
      | i+2 =>
        rw [pol,one_mul]
        exact (ih (i+1) (by omega)).trans (le_add_of_nonneg_right (pol_pos zero_le_one _).le)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [pol]
    | i+2 =>
      rw [pol,one_mul]
      have a := ih (i+1) (by omega)
      push_cast at a ⊢
      linarith [aux i]

theorem unit_gap (j : ℕ) (hj : 3 ≤ j) : 0 < oddGap j 1 := by
  have h₀ : 3 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₁ := pol_pos zero_le_one j
  unfold oddGap loss
  apply mul_pos (by unfold scale; positivity)
  rw [one_pow,← mul_div_assoc,mul_one]
  apply sub_pos.mpr
  rw [div_lt_one (by positivity)]
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) (pol_lower j) 2
  nlinarith

theorem odd_root_irrational {j : ℕ} (hj : 3 ≤ j) {t : ℝ} (ht : 0 < t)
    (he : oddGap j t = 0) : Irrational t := by
  by_contra hr
  have hz : 0 < scale 1 j := by unfold scale; positivity
  have h : ((j+1:ℕ):ℝ)*loss j t = 1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz.ne')).symm
  have h1 := rational_loss_le_one (by omega) ht h hr
  exact (unit_gap j hj).not_ge ((oddGap_le_iff (by omega) one_pos rfl ht.le).mpr h1 |>.trans_eq he)

private def Pair (t u a b : ℝ) : Prop :=
  ∃ c d : ℚ, a = c*t+d ∧ b = c*u+d

variable {t u a b c d : ℝ}

private theorem Pair.id (t u : ℝ) : Pair t u t u := ⟨1,0,by norm_num,by norm_num⟩

private theorem Pair.const (t u : ℝ) (q : ℚ) : Pair t u q q :=
  ⟨0,q,by norm_num,by norm_num⟩

private theorem Pair.add (h : Pair t u a b) (k : Pair t u c d) : Pair t u (a+c) (b+d) := by
  obtain ⟨x,y,rfl,rfl⟩ := h
  obtain ⟨z,w,rfl,rfl⟩ := k
  exact ⟨x+z,y+w,by push_cast; ring,by push_cast; ring⟩

variable {p q : ℚ}

private theorem Pair.mul (h : Pair t u a b) (k : Pair t u c d)
    (ht : t^2=p*t+q) (hu : u^2=p*u+q) : Pair t u (a*c) (b*d) := by
  obtain ⟨x,y,rfl,rfl⟩ := h
  obtain ⟨z,w,rfl,rfl⟩ := k
  refine ⟨x*z*p+x*w+y*z,x*z*q+y*w,?_,?_⟩
  · push_cast
    linear_combination (x:ℝ)*z * ht
  · push_cast
    linear_combination (x:ℝ)*z * hu

private theorem Pair.equal (h : Pair t u a b) (k : Pair t u c d)
    (hi : Irrational t) (he : a = c) : b = d := by
  obtain ⟨x,y,rfl,rfl⟩ := h
  obtain ⟨z,w,rfl,rfl⟩ := k
  by_cases e : (x:ℝ) = z
  · rw [e] at he ⊢
    linarith
  exact False.elim (hi ⟨(w-y)/(x-z),by
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr e)).2
    linarith⟩)

private theorem pair_pol (ht : t^2=p*t+q) (hu : u^2=p*u+q) (j : ℕ) :
    Pair t u (pol t j) (pol u j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simpa [pol] using Pair.const t u 1
    | i+2 =>
      rw [pol,pol]
      exact (ih (i+1) (by omega)).add ((Pair.id t u).mul (ih i (by omega)) ht hu)

private theorem pair_pow (ht : t^2=p*t+q) (hu : u^2=p*u+q) (j : ℕ) :
    Pair t u (t^j) (u^j) := by
  induction j with
  | zero => simpa using Pair.const t u 1
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul (Pair.id t u) ht hu

private theorem positive_root {j : ℕ} (ho : j%2 = 1)
    (h : ((j:ℝ)+1)*u^j = pol u j ^ 2) : 0 < u ∧ oddGap j u = 0 := by
  have h₀ : 0 ≤ u := by
    by_contra! hn
    have a := (Nat.odd_iff.mpr ho).pow_neg hn
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < (j:ℝ)+1) a).not_ge
      (h.symm ▸ sq_nonneg (pol u j))
  have hu : 0 < u := by
    refine h₀.lt_of_ne ?_
    intro he
    rw [← he,zero_pow (by omega : j ≠ 0),mul_zero] at h
    exact (sq_pos_of_pos (pol_pos le_rfl j)).ne h
  refine ⟨hu,?_⟩
  have hn := pol_pos hu.le j
  unfold oddGap loss
  rw [← mul_div_assoc,h,div_self (by positivity),sub_self,mul_zero]

theorem odd_root_no_quadratic {j : ℕ} (hj : 3 ≤ j) (ho : j%2=1)
    (ht : 0 < t) (he : oddGap j t = 0) (p q : ℚ) : t^2 ≠ p*t+q := by
  intro eq
  have hi := odd_root_irrational hj ht he
  let u := (p:ℝ)-t
  have hu : u^2=p*u+q := by unfold u; linear_combination eq
  have hz : 0 < scale 1 j := by unfold scale; positivity
  have hp := pol_pos ht.le j
  have h : ((j:ℝ)+1)*t^j = pol t j ^ 2 := by
    have a := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz.ne')
    rw [loss,← mul_div_assoc] at a
    exact (div_eq_one_iff_eq (by positivity)).mp a.symm
  have a : Pair t u ((j:ℝ)+1) ((j:ℝ)+1) := by
    simpa using Pair.const t u ((j:ℚ)+1)
  have b := pair_pol eq hu j
  have c : ((j:ℝ)+1)*u^j = pol u j ^ 2 := by
    rw [sq]
    exact (a.mul (pair_pow eq hu j) eq hu).equal (b.mul b eq hu) hi (by rw [sq] at h;exact h)
  have d := positive_root ho c
  have h₁ := (oddGap_le_iff (by omega) ht he d.1.le).mp d.2.ge
  have h₂ := (oddGap_le_iff (by omega) d.1 d.2 ht.le).mp he.ge
  exact hi ⟨p/2,by push_cast; unfold u at h₁ h₂; linarith⟩

end Patterns.Weighted.Eventual
