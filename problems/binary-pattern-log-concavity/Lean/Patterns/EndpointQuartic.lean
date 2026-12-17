import Patterns.LowThird

/-! The exact obstruction to a universal column bound. For any nonnegative
activity, compare the literal third score in the shortest descending family
with its own limit. At positive quartic sign every sufficiently long word
length violates even the two-candidate bound for cutoffs two and three. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Threshold

variable {z t : ℝ}

private theorem lead_strict {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : lead v < lead u := by
  have h2 := pow_le_pow_left₀ hu h.le 2
  have h3 := pow_le_pow_left₀ hu h.le 3
  have h4 := pow_le_pow_left₀ hu h.le 4
  have h5 := pow_le_pow_left₀ hu h.le 5
  unfold lead
  linarith

private theorem lead_test (hz : 0 < z) : lead z⁻¹ ≤ 0 ↔ quartic z ≤ 0 := by
  have e := lead_eq hz
  constructor
  · intro h
    by_contra! hq
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ z^5) h).not_gt
      (e.symm ▸ (mul_pos (by positivity : 0 < 2*z+1) hq))
  · intro h
    by_contra! hq
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*z+1) h).not_gt
      (e ▸ (mul_pos (by positivity : 0 < z^5) hq))

private theorem lead_zero (ht : 0 < t) (he : quartic t = 0) : lead t⁻¹ = 0 := by
  have a := lead_eq ht
  rw [he, mul_zero] at a
  exact (mul_eq_zero.mp a).resolve_left (by positivity)

theorem quartic_range (ht : 0 < t) (he : quartic t = 0) (hz : 0 ≤ z) :
    quartic z ≤ 0 ↔ z ≤ t := by
  rcases hz.eq_or_lt with h|hp
  · subst z
    exact iff_of_true (by norm_num [quartic]) ht.le
  rw [← lead_test hp, ← lead_zero ht he]
  rcases lt_trichotomy z t with h|h|h
  · exact iff_of_true (lead_strict (by positivity)
      ((inv_lt_inv₀ ht hp).mpr h)).le h.le
  · subst z
    simp
  · exact iff_of_false (not_le.mpr (lead_strict (by positivity)
      ((inv_lt_inv₀ hp ht).mpr h))) h.not_ge

theorem quartic_root :
    ∃! t : ℝ, 0 < t ∧ quartic t = 0 := by
  have hc : Continuous quartic := by unfold quartic; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (22/5:ℝ) ≤ 9/2)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (quartic (22/5)) (quartic (9/2)) from
      ⟨by norm_num [quartic], by norm_num [quartic]⟩)
  change quartic t = 0 at he
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  refine ⟨t, ⟨hp,he⟩, ?_⟩
  rintro z ⟨hz,h⟩
  exact le_antisymm ((quartic_range hp he hz.le).mp h.le) ((quartic_range hz h hp.le).mp he.le)

theorem quartic_enclosure (ht : 0 < t) (he : quartic t = 0) :
    4413436023838113/10^15 < t ∧ t < 4413436023838114/10^15 := by
  constructor
  · have hs : quartic (4413436023838113/10^15) < 0 := by norm_num [quartic]
    exact lt_of_le_of_ne ((quartic_range ht he (by norm_num)).mp hs.le)
      fun h => hs.ne (h.symm ▸ he)
  · exact lt_of_not_ge fun h => (show 0 < quartic (4413436023838114/10^15) by
      norm_num [quartic]).not_ge ((quartic_range ht he (by norm_num)).mpr h)

theorem quartic_tail (hz : 0 ≤ z) (hq : 0 < quartic z) : 22/5 < z := by
  obtain ⟨t,⟨hp,he⟩,_⟩ := quartic_root
  have h := lt_of_not_ge (mt (quartic_range hp he hz).mpr hq.not_ge)
  linarith [(quartic_enclosure hp he).1]

private def bound (u : ℝ) := |c5 u| + |c4 u| + |c3 u| + |c2 u| + |c1 u| + |c0 u|

private theorem lower_bound (u : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    lower x u ≤ bound u * x^5 := by
  have aux (a : ℝ) (i : ℕ) (hi : i ≤ 5) : a*x^i ≤ |a| * x^5 :=
    mul_le_mul (le_abs_self a) (pow_le_pow_right₀ hx hi)
      (pow_nonneg (by linarith) i) (abs_nonneg a)
  unfold lower bound
  simp only [add_mul]
  have h0 := aux (c0 u) 0 (by decide)
  have h1 := aux (c1 u) 1 (by decide)
  simp only [pow_zero, mul_one] at h0
  simp only [pow_one] at h1
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (aux _ 5 (by decide)) (aux _ 4 (by decide))) (aux _ 3 (by decide)))
    (aux _ 2 (by decide))) h1) h0

theorem eventual_step (hz : 0 ≤ z) (hq : 0 < quartic z) :
    ∀ᶠ i : ℕ in atTop, 0 < step i z := by
  have zp : 0 < z := by linarith [quartic_tail hz hq]
  have hl : 0 < lead z⁻¹ := lt_of_not_ge (mt (lead_test zp).mp hq.not_ge)
  obtain ⟨i,hi⟩ := exists_nat_gt (max 1 (bound z⁻¹ / lead z⁻¹))
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (hi.trans_le (Nat.cast_le.mpr hj))
  have hp : 0 < (j : ℝ) := by linarith
  rw [step_eq _ zp]
  apply mul_pos (by positivity)
  apply sub_pos.mpr
  exact (lower_bound _ h1.le).trans_lt
    ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).mp h2)
      (by positivity : 0 < (j : ℝ)^5)).trans_eq (by ring))

variable {Z : ℝ} (w : Family Z)
variable (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 1)
include hb hs hp

/-- Above the root, the third-score gaps eventually strictly increase to
their limit, at every activity without an upper cutoff. -/
theorem third_eventually_below (hq : 0 < quartic w.z) :
    ∀ᶠ n : ℕ in atTop, 0 < w.words n 3 ∧ w.gap false n 3 < w.gap false (n+1) 3 ∧
      w.gap false n 3 < boundary w.z := by
  have hz : 0 < w.z := by linarith [quartic_tail w.hz hq]
  obtain ⟨i,hi⟩ := eventually_atTop.1 (eventual_step w.hz hq)
  have inc (n : ℕ) (hn : i+6 ≤ n) : w.gap false n 3 < w.gap false (n+1) 3 := by
    obtain ⟨j,rfl⟩ : ∃ j, n=j+6 := ⟨n-6, by omega⟩
    rw [show j+6+1=j+1+6 by omega, (third_gap w hb hs hp hz j).2,
        (third_gap w hb hs hp hz (j+1)).2]
    exact (neighbor_sign j hz).2.2.mpr (hi j (by omega))
  filter_upwards [eventually_ge_atTop (i+6)] with n hn
  refine ⟨(third_support w hb hs hp hz n).mpr (by omega),inc n hn,
    (inc n hn).trans_le ?_⟩
  apply ge_of_tendsto (word_limit w hb hs hp)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (inc m (by omega)).le

theorem third_endpoint (N : ℕ) :
    (∀ n : ℕ, N ≤ n → 0 < w.words n 3 → boundary w.z < w.gap false n 3) ↔
      quartic w.z ≤ 0 := by
  constructor
  · intro h
    by_contra! hq
    obtain ⟨n,hn,hi,_,he⟩ := ((eventually_ge_atTop N).and
      (third_eventually_below w hb hs hp hq)).exists
    exact (h n hn hi).asymm he
  · intro hq n _ hi
    rcases le_or_gt w.z (22/5) with h|h
    · exact Low.third_strict w hb hs hp h n hi
    obtain ⟨t,⟨ht,he⟩,_⟩ := quartic_root
    have hz : w.z ≤ 9/2 := by
      linarith [(quartic_range ht he w.hz).mp hq, (quartic_enclosure ht he).2]
    exact (quartic_limit w hb hs hp h.le hz hq).2 _ ⟨n,hi,rfl⟩

theorem envelope_failure (K : ℕ) (hk : K = 2 ∨ K = 3) (hq : 0 < quartic w.z) :
    ∀ᶠ n : ℕ in atTop, 0 < w.words n 3 ∧
      w.gap false n 3 < Family.envelope 1 (by decide) w.z w.hz K := by
  have hz := quartic_tail w.hz hq
  have h := Low.oddGap_strict (by decide : 1 ≤ 3) (by norm_num : (0:ℝ) ≤ 2)
    (show 2 < w.z by linarith)
  rw [Low.third_boundary, Low.third_boundary] at h
  have h0 : boundary w.z < 0 := h.trans (by norm_num [boundary])
  rw [Low.envelope_normalized 1 (by decide) w.z w.hz K 3 (by omega) (by omega)
    (by omega) (by decide), Low.third_boundary]
  norm_num only [Nat.cast_one,one_pow, div_one]
  have hc : 0 < scale 1 K := by unfold scale; positivity
  rw [min_eq_right (h0.le.trans hc.le)]
  filter_upwards [third_eventually_below w hb hs hp hq] with n hn
  exact ⟨hn.1,hn.2.2⟩

end Patterns.Weighted.Threshold
