import Patterns.EventualMoment

/-! At a zero column limit the sign reduces to a quadratic comparison.
The effective activity enters only through y=p²/(p²+4z). -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Eventual

variable {Z : ℝ} (m : Model Z)
private def root (i : ℕ) := mass m (i+1)/mass m i

private theorem root_step (i : ℕ) :
    root m (i+1) = m.p + m.z / root m i := by
  have h₀ := mass_pos m i
  have h₁ := mass_pos m (i+1)
  unfold root
  rw [show i+1+1=i+2 by omega, mass]
  field_simp

private theorem x_root (i : ℕ) : x m i = (2*m.p*root m i-m.p^2)/disc m := by
  unfold x root
  rw [mul_div_assoc]

private theorem contact (h : m.rowShift = 0) (d : m.degreeShift = 1)
    (i : ℕ) (hc : column m 1 (i+1) = 0) :
    ((i:ℝ)+2) * root m (i+1) = ((i:ℝ)+3) * root m i := by
  have hz : 0 < scale 1 (i+1) := by unfold scale; positivity
  have he := (mul_eq_zero.mp hc).resolve_left hz.ne'
  rw [gamma,det_eq m (i+1) (by omega),d,h] at he
  simp only [Nat.add_zero,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] at he
  have hf := mass_pos m (i+1)
  have ht := mass_pos m i
  field_simp at he
  unfold root
  field_simp
  linarith only [he]

private theorem contact_equations (i : ℕ)
    (hc : ((i:ℝ)+2) * root m (i+1) = ((i:ℝ)+3) * root m i) :
    ((i:ℝ)+3) * x m i = ((i:ℝ)+2)*x m (i+1) - y m ∧
    ((i:ℝ)+3) * x m (i+2) = ((i:ℝ)+2)*x m (i+1) + y m ∧
    ((i:ℝ)+2) * x m (i+1)^2 = y m * (((i:ℝ)+3) - y m) := by
  have h₀ : 0 < root m i := div_pos (mass_pos m _) (mass_pos m _)
  have h₁ : 0 < root m (i+1) := div_pos (mass_pos m _) (mass_pos m _)
  have hd := disc_pos m
  have eq : (root m (i+1)-m.p)*root m i = m.z := by
    rw [root_step,add_sub_cancel_left,div_mul_cancel₀ _ h₀.ne']
  have h₂ : ((i:ℝ)+2)*root m (i+1)^2 = ((i:ℝ)+2)*m.p*root m (i+1)+((i:ℝ)+3)*m.z := by
    linear_combination (root m (i+1)-m.p) * hc + ((i:ℝ)+3) * eq
  simp only [x_root,y]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination -2*m.p * hc
  · rw [show i+2=i+1+1 by omega, root_step m (i+1)]
    field_simp
    linear_combination -2*m.p * h₂
  · field_simp
    unfold disc
    linear_combination 4*m.p^2 * h₂

/-- The single comparison at zero limiting gap. Its sign is the sign
of the first correction. -/
def check (p M Y : ℝ) :=
  ((p+1)*(M+1)+2*M*Y)^2-M*(M-1)^2*Y*(M+1-Y)

variable (w : Family Z)

theorem contact_formula (hb : w.base = true) (hs : w.start = true) (i : ℕ)
    (hc : column w.model (w.correction false) (i+1) = 0) :
    let M := (i:ℝ)+2
    let X := x w.model (i+1)
    let Y := y w.model
    M*X^2 = Y*(M+1-Y) ∧
    (M+1)*bend w (i+1) = (w.model.p+1)*(M+1) + 2*M*Y - M*(M-1)*X := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hs]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hs]
  rw [Family.correction,if_neg (by decide),hd,Nat.cast_one] at hc
  obtain ⟨a,b,c⟩ := contact_equations w.model i (contact w.model hr hd i hc)
  dsimp only
  refine ⟨by convert c using 1; ring,?_⟩
  rw [bend_formula w hb hs]
  linear_combination (((i:ℝ)+1)^2/2)*a + (((i:ℝ)+3)^2/2)*b

private theorem x_pos (i : ℕ) : 0 < x m (i+1) := by
  have h₀ : 0 < root m i := div_pos (mass_pos m _) (mass_pos m _)
  rw [x_root,root_step]
  have hp := m.hp
  have hz := m.hz
  have hp' : 0 < m.p := by linarith
  apply div_pos _ (disc_pos m)
  rw [show 2*m.p*(m.p + m.z/root m i)-m.p^2=m.p^2+2*m.p*(m.z/root m i) by ring]
  positivity

theorem contact_sign (hb : w.base = true) (hs : w.start = true) (i : ℕ)
    (hc : column w.model (w.correction false) (i+1) = 0) :
    let C := check w.model.p ((i:ℝ)+2) (y w.model)
    (0 < bend w (i+1) ↔ 0 < C) ∧ (bend w (i+1) < 0 ↔ C < 0) := by
  let M := (i:ℝ)+2
  let Y := y w.model
  let X := x w.model (i+1)
  have hy : 0 ≤ Y := div_nonneg (sq_nonneg _) (disc_pos w.model).le
  have hx : 0 < X := x_pos w.model _
  have hp : 0 < w.model.p := lt_of_lt_of_le zero_lt_one w.model.hp
  have ht : 0 < M-1 := by unfold M; linarith [(Nat.cast_nonneg (α := ℝ) i)]
  have hm : 0 < M := by linarith
  let A := (w.model.p+1)*(M+1)+2*M*Y
  let B := M*(M-1)*X
  have hab : 0 < (M+1)*(A+B) := by unfold A B; positivity
  obtain ⟨e,f⟩ := contact_formula w hb hs i hc
  have eq : check w.model.p M Y = (M+1)*(A+B)*bend w (i+1) := by
    change A^2-M*(M-1)^2*Y*(M+1-Y) = _
    rw [mul_right_comm (M+1),f]
    change _ = (A-B)*(A+B)
    unfold B
    linear_combination M*(M-1)^2 * e
  change (0 < bend w (i+1) ↔ 0 < check w.model.p M Y) ∧ (bend w (i+1) < 0 ↔ check w.model.p M Y < 0)
  rw [eq,mul_pos_iff_of_pos_left hab]
  exact ⟨Iff.rfl,⟨mul_neg_of_pos_of_neg hab,fun h => neg_of_mul_neg_right h hab.le⟩⟩

theorem contact_words (hb : w.base = true) (hs : w.start = true) (i : ℕ)
    (hc : column w.model (w.correction false) (i+1) = 0) :
    let C := check w.model.p ((i:ℝ)+2) (y w.model)
    ∀ᶠ n : ℕ in atTop, 0 < w.words n (i+1) ∧
      (0 < C → 0 < w.gap false n (i+1)) ∧ (C < 0 → w.gap false n (i+1) < 0) := by
  have h := gap_first w (i+1) (by omega)
  rw [hc] at h
  simp only [sub_zero] at h
  obtain ⟨a,b⟩ := contact_sign w hb hs i hc
  have u : 0 < ((i+1:ℕ):ℝ)+1 := by positivity
  refine (w.supported_eventually (i+1)).and (Eventually.and ?_ ?_)
  · by_cases c : 0 < check w.model.p ((i:ℝ)+2) (y w.model)
    · filter_upwards [h.eventually_const_lt (mul_pos u (a.mpr c))] with n hn _
      exact pos_of_mul_pos_right hn (by positivity)
    · exact Eventually.of_forall fun n e => False.elim (c e)
  · by_cases c : check w.model.p ((i:ℝ)+2) (y w.model) < 0
    · filter_upwards [h.eventually_lt_const (mul_neg_of_pos_of_neg u (b.mpr c))] with n hn _
      exact neg_of_mul_neg_right hn (by positivity)
    · exact Eventually.of_forall fun n e => False.elim (c e)

end Patterns.Weighted.Eventual
