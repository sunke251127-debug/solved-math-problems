import Patterns.ConvPowerReverse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Sharpness of the entire square of exponents. Only capacities that
are natural numbers are used, and no lower shifts are needed. -/

noncomputable section
open Filter Topology Finset
namespace Patterns.Conv

variable {α β : ℝ}

private def firstRatio (α β : ℝ) (m : ℕ) :=
  (1/2 : ℝ)^α * (1-1/(m:ℝ))^β

private def shortRow (z : ℝ) (i : ℕ) := if i ≤ 1 then 1 else if i = 2 then z else 0

private theorem shortRow_powers {m : ℕ} (hm : 2 ≤ m) :
    Powers α β 0 m (shortRow (firstRatio α β m)) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hz : 0 < firstRatio α β m := by
    have hp : 0 < 1-1/(m:ℝ) := by rw [sub_pos,div_lt_iff₀ (by linarith)]; linarith
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hp _)
  have supp (i : ℕ) : 0 < shortRow (firstRatio α β m) i ↔ i ≤ 2 := by
    unfold shortRow
    split
    · simp only [zero_lt_one,true_iff]; omega
    split
    · simp only [hz,true_iff]; omega
    · simp only [lt_self_iff_false,false_iff]; omega
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · intro i
    unfold shortRow
    split
    · exact zero_le_one
    split
    · exact hz.le
    · exact le_rfl
  · intro i j k _ hj _ hk
    exact (supp j).mpr (hj.trans ((supp k).mp hk))
  · intro i hi
    exact_mod_cast ((supp i).mp hi).trans hm
  · intro i _ hi
    have := (supp _).mp hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp only [shortRow,firstRatio]
      norm_num
    · have hx : 0 ≤ 1-1/((m:ℝ)-1) := by rw [sub_nonneg,div_le_iff₀ (by linarith)]; linarith
      rw [show shortRow (firstRatio α β m) (1+2)=0 by simp [shortRow],mul_zero,Nat.cast_one]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hx _)) (sq_nonneg _)

private def spike (i : ℕ) : ℝ := if i = 1 then 1 else 0

private theorem spike_pos (i : ℕ) : 0 < spike i ↔ i = 1 := by
  by_cases h : i = 1 <;> simp [spike,h]

private theorem spike_powers : Powers α β 0 1 spike := by
  refine ⟨le_rfl, fun i => by unfold spike; split <;> norm_num,?_,?_,?_⟩
  · intro i j k hi hk hp hq
    simp only [spike_pos] at hp hq ⊢
    omega
  · intro i hi
    rw [spike_pos] at hi
    simp [hi]
  · intro i hi hj
    simp only [spike_pos] at hi hj
    omega

theorem PowerClosed.nonneg (h : PowerClosed α β) : 0 ≤ α := by
  have h₁ := h 2 1 _ _ (shortRow_powers (by decide)) (by simpa using
    (spike_powers (α := α) (β := β)))
  have he := h₁.step 1 (by norm_num [convolve,sum_range_succ,shortRow,spike])
    (by norm_num [convolve,sum_range_succ,shortRow,spike])
  norm_num [convolve,sum_range_succ,shortRow,spike,firstRatio] at he
  by_contra! hn
  have hlt := Real.rpow_lt_rpow_of_neg (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 2/3) hn
  exact (mul_lt_mul_of_pos_right hlt
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) β)).not_ge he

private theorem firstRatio_limit (α β : ℝ) :
    Tendsto (firstRatio α β) atTop (𝓝 ((1/2:ℝ)^α)) := by
  have h₁ : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun m : ℕ => 1-(1:ℝ)/m) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h₁
  have h₃ := h₂.rpow_const (p := β) (Or.inl one_ne_zero)
  simpa only [firstRatio,Real.one_rpow,mul_one] using
    (tendsto_const_nhds (x := (1/2:ℝ)^α)).mul h₃

private theorem double_short (h : PowerClosed α β) (m : ℕ) (hm : 2 ≤ m) :
    1+2*firstRatio α β m ≤ 4*firstRatio α β (m+m) := by
  have row := shortRow_powers (α := α) (β := β) hm
  have hh := h m m _ _ row row
  have he := hh.step 0 (by norm_num [convolve,sum_range_succ,shortRow])
    (by norm_num [convolve,sum_range_succ,shortRow])
  norm_num [convolve,sum_range_succ,shortRow] at he
  unfold firstRatio at *
  rw [Nat.cast_add]
  simp only [one_div] at he ⊢
  linarith only [he]

theorem PowerClosed.le_one (h : PowerClosed α β) : α ≤ 1 := by
  have hl := firstRatio_limit α β
  have hr := hl.comp (show Tendsto (fun m : ℕ => m+m) atTop atTop from
    tendsto_atTop_mono (fun m => Nat.le_add_right m m) tendsto_id)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (2:ℝ))).mul hl)
  have h₂ := (tendsto_const_nhds (x := (4:ℝ))).mul hr
  have he := le_of_tendsto_of_tendsto h₁ h₂
    ((eventually_ge_atTop (2:ℕ)).mono fun m hm => double_short h m hm)
  by_contra! hn
  have hh := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1) hn
  rw [Real.rpow_one] at hh
  linarith

theorem powerClosed_iff :
    PowerClosed α β ↔ (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) := by
  constructor
  · exact fun h => ⟨⟨h.nonneg,h.le_one⟩,h.swap.nonneg,h.swap.le_one⟩
  rintro ⟨⟨hα,hα'⟩,hβ,hβ'⟩ m n a b ha hb
  rw [Nat.cast_add]
  simpa only [zero_add] using ha.convolve hb hα hα' hβ hβ'

end Patterns.Conv
