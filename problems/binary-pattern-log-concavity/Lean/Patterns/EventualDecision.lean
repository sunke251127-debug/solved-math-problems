import Patterns.EventualQuadratic
import Patterns.EventualContact
import Patterns.LowColumn

/-! A strict, two-way test on the actual odd column at the critical weight.
It works at every positive cutoff, including score one. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Eventual
open Switch Low Family

/-- The contact expression in the normalized activity. -/
def criterion (P j : ℕ) (t : ℝ) := check P ((j:ℝ)+1) (1/(1+4*t))

private theorem quadratic_form (P M : ℚ) {t : ℝ} (ht : 0 < t)
    (hp : 0 < P) (hm : 0 < M) (he : check P M (1/(1+4*t)) = 0) :
    ∃ p q : ℚ, t^2 = p*t+q := by
  let A := (P+1)*(M+1)
  let B := M*(M-1)^2
  have ha : (0:ℝ) < A := by unfold A; positivity
  have hb :
      ((A:ℝ)*(1+4*t)+2*M)^2-(B:ℝ)*(((M:ℝ)+1)*(1+4*t)-1) = 0 := by
    unfold A B
    push_cast
    unfold check at he
    field_simp at he
    linear_combination he
  refine ⟨(B*(M+1)-2*A*(A+2*M))/(4*A^2), (B*M-(A+2*M)^2)/(16*A^2), ?_⟩
  push_cast
  field_simp
  linear_combination 4 * hb

theorem criterion_ne {P j : ℕ} (hp : 1 ≤ P) (ho : j%2 = 1)
    {t : ℝ} (ht : 0 < t) (he : oddGap j t = 0) : criterion P j t ≠ 0 := by
  by_cases hj : j=1
  · subst j
    norm_num [oddGap,scale,loss,pol] at he
    have h : t = 1/2 := by linarith
    rw [h]
    norm_num [criterion,check]
    have h' : 1 ≤ (P:ℝ) := by exact_mod_cast hp
    intro e
    nlinarith
  intro hz
  have h : check (↑(P:ℚ)) (↑((j:ℚ)+1)) (1/(1+4*t)) = 0 := by
    push_cast
    exact hz
  obtain ⟨p,q,eq⟩ := quadratic_form P ((j:ℚ)+1) ht (by positivity) (by positivity) h
  exact odd_root_no_quadratic (by omega) ho ht he p q eq

variable {Z : ℝ} (w : Family Z) {P j : ℕ}

theorem down_limit (hb : w.base = true) (hs : w.start = true)
    (hp : w.a+w.b = P) (ho : j%2=1) :
    column w.model (w.correction false) j = oddGap j (w.z/(P:ℝ)^2) := by
  have hp' : 1 ≤ P := hp ▸ w.hp
  let v := shortest P hp' w.z w.hz
  have hm : w.model.p = v.model.p := by simp [Family.model,v,shortest,← hp]
  have hd : w.model.degreeShift = v.model.degreeShift := by
    simp [Family.model,v,shortest,hb,hs]
  have hr : w.model.rowShift = v.model.rowShift := by
    simp [Family.model,v,shortest,hb,hs]
  have he : w.model.boundary = v.model.boundary := by
    simp [Family.model,v,shortest,hb,hs]
  have hz : w.model.z = v.model.z := rfl
  have ha (i : ℕ) : mass w.model i = mass v.model i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 | 1 => simp [mass,hm,he]
      | r+2 => rw [mass,mass,hm,hz,ih r (by omega),ih (r+1) (by omega)]
  refine Eq.trans ?_ (shortest_odd_limit P hp' w.z w.hz j ho)
  change _ = column v.model (v.correction false) j
  simp only [column,gamma,correction,det,ha,hm,hd,hr,he,hz]

theorem critical_words (hb : w.base = true) (hs : w.start = true)
    (hp : w.a+w.b = P) (ho : j%2=1)
    (he : oddGap j (w.z/(P:ℝ)^2) = 0) :
    let C := criterion P j (w.z/(P:ℝ)^2)
    ∀ᶠ n : ℕ in atTop, 0 < w.words n j ∧
      (0 < w.gap false n j ↔ 0 < C) ∧ (w.gap false n j < 0 ↔ C < 0) := by
  have hp' : 1 ≤ P := hp ▸ w.hp
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp'
  have hz := w.hz
  have ht : 0 < w.z/(P:ℝ)^2 := by
    refine lt_of_le_of_ne (by positivity) ?_
    intro e
    rw [← e] at he
    have h : 0 < oddGap j 0 := by
      simp only [oddGap,loss,zero_pow (show j ≠ 0 by omega),zero_div,mul_zero,sub_zero,mul_one]
      unfold scale
      positivity
    exact h.ne' he
  have hne := criterion_ne hp' ho ht he
  have hc := (down_limit w hb hs hp ho).trans he
  have hr : w.model.p = P := by simp [Family.model,← hp]
  have hy : y w.model = 1/(1+4*(w.z/(P:ℝ)^2)) := by
    unfold y disc
    rw [hr,show w.model.z = w.z by rfl]
    field_simp
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have h := contact_words w hb hs i hc
  dsimp only at h ⊢
  rw [hr,hy] at h
  unfold criterion at hne ⊢
  push_cast at hne ⊢
  rw [show (i:ℝ)+1+1 = (i:ℝ)+2 by ring] at hne ⊢
  filter_upwards [h] with n hn
  obtain ⟨a,b,c⟩ := hn
  rcases lt_or_gt_of_ne hne with e|e
  · exact ⟨a,iff_of_false (c e).not_gt e.not_gt,iff_of_true (c e) e⟩
  · exact ⟨a,iff_of_true (b e) e,iff_of_false (b e).not_gt e.not_gt⟩

end Patterns.Weighted.Eventual
