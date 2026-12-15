import Patterns.NestedLeading
import Patterns.WeightedLimit

/-! Limits and obstructions for all nested chains with at least two
extra patterns. The strict finite inequality is a separate question. -/

open Filter Topology
noncomputable section
namespace Patterns.Nested.Chain

variable (p : Chain)

def gap (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (n k : ℕ) : ℝ :=
  ((if useDegree then (k : ℝ)+shift base u else k)+1) *
    (1 - p.count base u l z n (k-1) * p.count base u l z n (k+1) / p.count base u l z n k^2)

def cutoff (base u useDegree : Bool) (K : ℕ) : ℝ :=
  if useDegree then 1 else ((K : ℝ)+1) / (K+shift base u+1)

/-- Only the first column for the upward base and downward extras
gets an additional term. -/
def column (base u useDegree : Bool) (k : ℕ) : ℝ :=
  cutoff base u useDegree k *
    (if !base && u && k == 1 then 1 + 1 / ((p.width 0 : ℝ)+1) else 1)

private theorem column_mass (base u useDegree : Bool) (j : ℕ) :
    p.column base u useDegree (j+1) =
    cutoff base u useDegree (j+1) *
      (1 + (((j+1+shift base u : ℕ) : ℝ)) *
       (p.mass base u (j+1)^2 - p.mass base u j * p.mass base u (j+2)) /
         p.mass base u (j+1)^2) := by
  unfold column
  congr 1
  cases base <;> cases u <;> cases j <;> simp [mass, shift, pow_succ]
  all_goals first | (ring_nf; simp) | (field_simp; ring)

private theorem gap_scale (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (n k : ℕ) :
    p.gap base u l z useDegree n k =
      cutoff base u useDegree k * ((((k+shift base u : ℕ) : ℝ)+1) *
        (1 - p.count base u l z n (k-1) * p.count base u l z n (k+1) / p.count base u l z n k^2)) := by
  cases useDegree
  · simp only [cutoff, gap, Bool.false_eq_true, if_false, Nat.cast_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · simp [gap, cutoff]

theorem gap_degree (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (n k : ℕ) :
    p.gap base u l z useDegree n k =
      cutoff base u useDegree k * p.gap base u l z true n k := by
  rw [p.gap_scale base u l z useDegree]
  simp [gap]

theorem gap_tendsto (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => p.gap base u (l+2) z useDegree n k) atTop
      (𝓝 (p.column base u useDegree k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  let q := j+shift base u
  let t := ((q+1 : ℕ) : ℝ)
  let v := (q.factorial : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hv : 0 < v := by dsimp [v]; exact_mod_cast Nat.factorial_pos q
  have hb := (p.mass_pos base u (j+1)).ne'
  have h₀ := p.count_leading base u l z j
  have h₁ := p.count_leading base u l z (j+1)
  have h₂ := p.count_leading base u l z (j+2)
  have hq : j+1+shift base u = q+1 := by dsimp [q]; omega
  have hq' : j+2+shift base u = q+2 := by dsimp [q]; omega
  have hf₁ : ((q+1).factorial : ℝ) = t*v := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hf₂ : ((q+2).factorial : ℝ) = (t+1)*(t*v) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hf₁, Nat.cast_add (q+1), Nat.cast_one]
  rw [hq, hf₁] at h₁
  rw [hq', hf₂] at h₂
  have hdiv := (h₀.mul h₂).div (h₁.pow 2)
    (pow_ne_zero 2 (div_ne_zero hb (mul_ne_zero ht.ne' hv.ne')))
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul (t+1)).const_mul
    (cutoff base u useDegree (j+1))
  rw [Weighted.gap_value _ _ _ _ _ hb ht hv] at hlim
  rw [p.column_mass, hq]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [gap_scale, Nat.add_one_sub_one, hq]
  change cutoff base u useDegree (j+1) * ((t+1) * (1 - ((p.count base u (l+2) z n j / (n : ℝ)^q) *
      (p.count base u (l+2) z n (j+2) / (n : ℝ)^(q+2)) / (p.count base u (l+2) z n (j+1) / (n : ℝ)^(q+1))^2))) = _
  rw [normalized_ratio _ _ _ _ q hx]

theorem cutoff_mono (base u useDegree : Bool) (K k : ℕ) (hk : K ≤ k) :
    cutoff base u useDegree K ≤ cutoff base u useDegree k := by
  cases useDegree
  · simp only [cutoff, Bool.false_eq_true, if_false]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (K : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (shift base u))]
  · simp [cutoff]

theorem cutoff_le_column (base u useDegree : Bool) (K k : ℕ) (hk : K ≤ k) :
    cutoff base u useDegree K ≤ p.column base u useDegree k := by
  have h₀ : 0 ≤ cutoff base u useDegree k := by
    unfold cutoff
    split <;> positivity
  apply (cutoff_mono base u useDegree K k hk).trans
  unfold column
  apply le_mul_of_one_le_right h₀
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

private theorem witness (base u useDegree : Bool) (K : ℕ) :
    ∃ k, (k = K ∨ k = K+1) ∧ p.column base u useDegree k = cutoff base u useDegree K := by
  by_cases h : (!base && u && K == 1) = true
  · simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨2, Or.inr rfl, by cases useDegree <;> norm_num [column, cutoff, shift]⟩
  · exact ⟨K, Or.inl rfl, by rw [column, if_neg h, mul_one]⟩

theorem cutoff_isLeast (base u useDegree : Bool) (K : ℕ) :
    IsLeast {v : ℝ | ∃ k : ℕ, K ≤ k ∧ p.column base u useDegree k = v}
      (cutoff base u useDegree K) := by
  obtain ⟨k, hk, hv⟩ := p.witness base u useDegree K
  refine ⟨⟨k, by omega, hv⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact p.cutoff_le_column base u useDegree K j hj

theorem cutoff_tendsto (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (K : ℕ)
    (hK : 1 ≤ K) :
    ∃ k, (k = K ∨ k = K+1) ∧
      Tendsto (fun n => p.gap base u (l+2) z useDegree n k) atTop
        (𝓝 (cutoff base u useDegree K)) := by
  obtain ⟨k, hk, hv⟩ := p.witness base u useDegree K
  rw [← hv]
  exact ⟨k, hk, p.gap_tendsto base u l z useDegree k (by omega)⟩

theorem eventually_pos (base u : Bool) (l : ℕ) (z : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, 0 < p.count base u (l+2) z n k := by
  have hv : 0 < p.mass base u k / ((k+shift base u).factorial : ℝ) := by
    apply div_pos (p.mass_pos _ _ _)
    exact_mod_cast Nat.factorial_pos _
  filter_upwards [eventually_ge_atTop 1,
    (p.count_leading base u l z k).eventually_const_lt hv] with n hn he
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (div_pos_iff_of_pos_right (pow_pos hp _)).mp he

/-- An arbitrarily late witness on three consecutive positive columns. -/
theorem larger_fails (base u : Bool) (l : ℕ) (z : ℝ) (useDegree : Bool) (K : ℕ)
    (hK : 1 ≤ K) (x : ℝ) (hx : cutoff base u useDegree K < x) (N : ℕ) :
    ∃ n k, 1 ≤ n ∧ N ≤ n ∧ (k = K ∨ k = K+1) ∧
      0 < p.count base u (l+2) z n (k-1) ∧ 0 < p.count base u (l+2) z n k ∧
      0 < p.count base u (l+2) z n (k+1) ∧ p.gap base u (l+2) z useDegree n k < x := by
  obtain ⟨k, hk, h⟩ := p.cutoff_tendsto base u l z useDegree K hK
  have he := p.eventually_pos base u l z
  obtain ⟨n, hn, h₀, h₁, h₂, hgap⟩ :=
    ((eventually_ge_atTop (max N 1)).and ((he (k-1)).and ((he k).and
      ((he (k+1)).and (h.eventually_lt_const hx))))).exists
  exact ⟨n, k, by omega, by omega, hk, h₀, h₁, h₂, hgap⟩

end Patterns.Nested.Chain
