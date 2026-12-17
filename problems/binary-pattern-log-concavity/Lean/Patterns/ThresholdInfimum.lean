import Patterns.ThresholdSwitches

/-! At and below the quartic root the infimum is a strict limit. Above the
root it is attained and is strictly below the limiting value. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Threshold

variable {Z z : ℝ} (w : Family Z)

def boundary (z : ℝ) := (4/5)*(1-4*z^3/(1+2*z)^2)

def supported (w : Family Z) := {g : ℝ | ∃ n : ℕ, 0 < w.words n 3 ∧ g = w.gap false n 3}

theorem word_limit (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1) :
    Tendsto (fun n => w.gap false n 3) atTop (𝓝 (boundary w.z)) := by
  have hp' : w.model.p = 1 := by
    change (w.a : ℝ)+w.b = 1
    exact_mod_cast hp
  have he : w.model.boundary = 0 := by simp [Family.model, hb, hu]
  have hr : w.model.rowShift = 0 := by simp [Family.model, hb, hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model, hb, hu]
  have hv : w.model.z = w.z := rfl
  have lim : column w.model (w.correction false) 3 = boundary w.z := by
    norm_num [column, gamma, scale, det, Family.correction, hr, hd, he, hp', hv, mass, boundary]
    ring
  rw [← lim]
  exact w.gap_tendsto false 3 (by decide)

private theorem shifted_limit (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : 0 < w.z) :
    Tendsto (fun n : ℕ => value n w.z) atTop (𝓝 (boundary w.z)) := by
  apply ((word_limit w hb hu hp).comp (tendsto_add_atTop_nat 6)).congr'
  exact Eventually.of_forall fun n => (third_gap w hb hu hp hz n).2

theorem quartic_limit (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : 22/5 ≤ w.z) (ht : w.z ≤ 9/2) (hq : quartic w.z ≤ 0) :
    sInf (supported w) = boundary w.z ∧ ∀ g ∈ supported w, boundary w.z < g := by
  have h : 0 < w.z := by linarith
  have hv : StrictAnti (fun n : ℕ => value n w.z) :=
    strictAnti_nat_of_succ_lt fun i => (neighbor_sign i h).1.mpr
      (quartic_nonpos (Nat.cast_nonneg _) hz ht hq)
  have lt : ∀ g ∈ supported w, boundary w.z < g := by
    rintro _ ⟨n,hn,rfl⟩
    have h6 := (third_support w hb hu hp h n).mp hn
    obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6, by omega⟩
    rw [(third_gap w hb hu hp h x).2]
    refine lt_of_le_of_lt ?_ (hv (Nat.lt_succ_self x))
    apply le_of_tendsto (shifted_limit w hb hu hp h)
    filter_upwards [eventually_ge_atTop (x+1)] with i hi
    exact hv.antitone hi
  refine ⟨?_,lt⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,6,(third_support w hb hu hp h 6).2 le_rfl,rfl⟩
  · exact fun g hg => (lt g hg).le
  · intro y hy
    obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 6).and
      ((word_limit w hb hu hp).eventually_lt_const hy)).exists
    exact ⟨_,⟨n,(third_support w hb hu hp h n).2 hn,rfl⟩,he⟩

private theorem eventual_positive (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (hq : 0 < quartic z) : ∃ i : ℕ, 0 < step i z := by
  have zp : 0 < z := by linarith
  have hl : 0 < lead z⁻¹ := by
    have eq := lead_eq zp
    exact pos_of_mul_pos_right (eq.symm ▸
      (mul_pos (by positivity : 0 < 2*z+1) hq) : 0 < z^5 * lead z⁻¹) (by positivity)
  obtain ⟨i,hi⟩ := exists_nat_gt (max 1 (lower 1 z⁻¹ / lead z⁻¹))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hi
  have hp : 0 < (i : ℝ) := by linarith
  have hu : 2/9 ≤ z⁻¹ := by rw [← one_div, le_div_iff₀ zp]; linarith
  have hv : z⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ zp]; linarith
  obtain ⟨a,b,c,d,e,f⟩ := coefficients_pos hu hv
  have bound : lower i z⁻¹ ≤ lower 1 z⁻¹*(i : ℝ)^5 := by
    have he (n : ℕ) (hn : n ≤ 5) := pow_le_pow_right₀ h1.le hn
    have h0 := he 0 (by decide)
    have ha := he 1 (by decide)
    simp only [pow_zero] at h0
    simp only [pow_one] at ha
    unfold lower
    simp only [one_pow, mul_one, add_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (he 4 (by decide)) b.le))
      (mul_le_mul_of_nonneg_left (he 3 (by decide)) c.le))
      (mul_le_mul_of_nonneg_left (he 2 (by decide)) d.le))
      (mul_le_mul_of_nonneg_left ha e.le)) (le_mul_of_one_le_right f.le h0)
  refine ⟨i,?_⟩
  rw [step_eq _ zp]
  apply mul_pos (by positivity)
  apply sub_pos.mpr
  exact bound.trans_lt ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).mp h2)
    (by positivity : 0 < (i : ℝ)^5)).trans_eq (by ring))

theorem quartic_minimum (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : 22/5 ≤ w.z) (ht : w.z ≤ 9/2) (hq : 0 < quartic w.z) :
    ∃ j : ℕ, step j w.z ≤ 0 ∧ 0 < step (j+1 : ℕ) w.z ∧
      IsLeast (supported w) (w.gap false (j+7) 3) ∧
      w.gap false (j+7) 3 < boundary w.z := by
  classical
  have h : 0 < w.z := by linarith
  have ex := eventual_positive hz ht hq
  let m := Nat.find ex
  have hm : 0 < step m w.z := Nat.find_spec ex
  have hm0 : m ≠ 0 := by
    intro he
    have hn : step 0 w.z = -(6400*w.z^4*(6*w.z+3)) := by
      unfold step numerator left center right
      ring
    rw [he, Nat.cast_zero, hn] at hm
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity))) hm
  obtain ⟨j,hj⟩ : ∃ j, m=j+1 := ⟨m-1, by omega⟩
  have hlo : step j w.z ≤ 0 :=
    le_of_not_gt (Nat.find_min ex (show j < m by omega))
  rw [hj] at hm
  refine ⟨j,hlo,hm,⟨⟨j+7,(third_support w hb hu hp h _).2 (by omega),rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨n,hn,rfl⟩
    have h6 := (third_support w hb hu hp h n).mp hn
    obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6, by omega⟩
    rw [show j+7=j+1+6 by omega,(third_gap w hb hu hp h (j+1)).2,
      (third_gap w hb hu hp h x).2]
    by_cases he : x = j+1
    · exact he ▸ le_rfl
    rcases hlo.eq_or_lt with heq|hlt
    · obtain ⟨e,d⟩ := double_minimum hz ht heq
      rw [← e]
      by_cases hx : x = j
      · rw [hx]
      exact (d x hx he).le
    · exact (strict_minimum hz ht hlt hm x he).le
  · rw [show j+7=j+1+6 by omega,(third_gap w hb hu hp h (j+1)).2]
    refine ((neighbor_sign (j+1) h).2.2.mpr hm).trans_le ?_
    apply ge_of_tendsto (shifted_limit w hb hu hp h)
    filter_upwards [eventually_ge_atTop (j+1+1)] with x hx
    induction x, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ x hx ih =>
      exact ih.trans ((neighbor_sign x h).2.2.mpr (step_length
        (Nat.cast_nonneg _) (by exact_mod_cast (show j+1 < x by omega) :
          ((j+1 : ℕ) : ℝ) < x) hz ht hm.le)).le

end Patterns.Weighted.Threshold
