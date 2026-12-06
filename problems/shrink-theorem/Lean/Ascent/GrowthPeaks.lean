import Ascent.Growth

namespace Ascent.Growth

open Real Filter
open scoped Topology

private theorem maximum_of_tendsto_zero (a : ℕ → ℝ) (n : ℕ) (hn : 0 < a n)
    (ha : Tendsto a atTop (𝓝 0)) : ∃ m, 0 < a m ∧ ∀ i, a i ≤ a m := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hn))
  let s := Finset.range (max M (n+1))
  have hns : n ∈ s := Finset.mem_range.2 (by omega)
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s a ⟨n,hns⟩
  refine ⟨m,lt_of_lt_of_le hn (hmax _ hns),?_⟩
  intro i
  by_cases hi : i ∈ s
  · exact hmax _ hi
  · have hi' : M ≤ i := by
      dsimp [s] at hi
      simp only [Finset.mem_range, not_lt] at hi
      omega
    exact (hM i hi').le.trans (hmax _ hns)

private theorem weighted_tendsto_zero (b : ℕ → ℝ) (R : ℕ) (hR : 1<R)
    (hb : ∀ n, 0 < b n) (hsmall : Tendsto (fun n : ℕ => log (b n)/(n:ℝ)) atTop atBot) :
    Tendsto (fun n : ℕ => b n*(R:ℝ)^n) atTop (𝓝 0) := by
  have hR0 : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hneg : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Real.tendsto_exp_atBot.comp hneg)
  · exact Eventually.of_forall fun n => mul_nonneg (hb n).le (pow_nonneg hR0.le n)
  · filter_upwards [hsmall.eventually_le_atBot (-log (R:ℝ)-1), eventually_gt_atTop (0:ℕ)]
      with n hn hn0
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    have hlog := (div_le_iff₀ hnR).1 hn
    change b n*(R:ℝ)^n ≤ exp (-(n:ℝ))
    rw [← Real.log_le_iff_le_exp (mul_pos (hb n) (pow_pos hR0 n)),
      Real.log_mul (hb n).ne' (pow_pos hR0 n).ne', Real.log_pow]
    nlinarith only [hlog]

/-- Lower estimates on occasional far terms force global weighted maxima
at indices which grow faster than every prescribed power of R. -/
theorem large_peaks (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hunit : ∀ n, b n ≤ 1)
    (hsmall : Tendsto (fun n : ℕ => log (b n)/(n:ℝ)) atTop atBot)
    (hlarge : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, -(ε*n*log n) ≤ log (b n))
    (R₀ c : ℝ) (d N : ℕ) (_hc : 0 ≤ c) :
    ∃ R m : ℕ, R₀ ≤ (R:ℝ) ∧ 1 < R ∧
      (N:ℝ) + c*(R:ℝ)^d ≤ (m:ℝ) ∧ 0 < b m ∧
      ∀ i, b i*(R:ℝ)^i ≤ b m*(R:ℝ)^m := by
  let ε : ℝ := 1 / (2*((d:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlarge ε hε)
  obtain ⟨R,hR⟩ := exists_nat_gt (max (max R₀ (2*((N:ℝ)+c))) (max (K:ℝ) 1))
  have hR₀ : R₀ ≤ (R:ℝ) := by grind
  have hRc : 2*((N:ℝ)+c) ≤ R := by grind
  have hRK : (K:ℝ) ≤ R := by grind
  have hR1 : (1:ℝ) < R := by grind
  have hRnat : 1 < R := by exact_mod_cast hR1
  have hR0 : (0:ℝ) < R := lt_trans zero_lt_one hR1
  have hRlog := log_pos hR1
  let n := R^(d+1)
  have hpow : (1:ℝ) ≤ (R:ℝ)^d := one_le_pow₀ hR1.le
  have hncast : (n:ℝ) = (R:ℝ)^(d+1) := by simp [n]
  have hRle : R ≤ n := by
    dsimp [n]
    rw [pow_succ]
    have hh : 1 ≤ R^d := one_le_pow₀ (by omega)
    nlinarith
  have hKn : K ≤ n := le_trans (by exact_mod_cast hRK) hRle
  have hl := hK n hKn
  have hln : log (n:ℝ) = ((d:ℝ)+1)*log (R:ℝ) := by
    rw [hncast, Real.log_pow, Nat.cast_add_one]
  have hl' : -((n:ℝ)*log (R:ℝ)/2) ≤ log (b n) := by
    rw [hln] at hl
    convert hl using 1
    dsimp [ε]
    field_simp
  obtain ⟨m,_,hmax⟩ := maximum_of_tendsto_zero (fun i => b i*(R:ℝ)^i) n
    (mul_pos (hb n) (pow_pos hR0 n)) (weighted_tendsto_zero b R hRnat hb hsmall)
  have hbound : b n*(R:ℝ)^n ≤ (R:ℝ)^m :=
    (hmax n).trans (by simpa using mul_le_mul_of_nonneg_right (hunit m) (pow_nonneg hR0.le m))
  have hlog := Real.log_le_log (mul_pos (hb n) (pow_pos hR0 n)) hbound
  rw [Real.log_mul (hb n).ne' (pow_pos hR0 n).ne', Real.log_pow, Real.log_pow] at hlog
  have hm : (n:ℝ)/2 ≤ m := by
    apply le_of_mul_le_mul_right (a := log (R:ℝ)) _ hRlog
    nlinarith only [hl',hlog]
  refine ⟨R,m,hR₀,hRnat,le_trans ?_ hm,hb m,hmax⟩
  rw [hncast,pow_succ]
  have h1 := mul_le_mul_of_nonneg_right hRc (pow_nonneg hR0.le d)
  have h2 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  nlinarith only [h1,h2]

/-- Apply the two logarithmic bounds to the factorial-normalized coefficients.
The conclusion has the large-peak signature needed by the recurrence criterion. -/
theorem egf_large_peaks (A : ℕ → ℕ) (c₁ c₂ : ℝ) (hp : ∀ n, 0 < A n)
    (hfac : ∀ n, A n ≤ n.factorial)
    (h : ∀ᶠ n : ℕ in atTop,
      n*log n - 2*n*log (log n) - c₁*n ≤ log (A n : ℝ) ∧
      log (A n : ℝ) ≤ n*log n - 2*n*log (log n) + c₂*n)
    (R₀ c : ℝ) (d N : ℕ) (hc : 0 ≤ c) :
    ∃ R m : ℕ, R₀ ≤ (R:ℝ) ∧ 1 < R ∧
      (N:ℝ) + c*(R:ℝ)^d ≤ (m:ℝ) ∧ 0 < (A m:ℝ)/m.factorial ∧
      ∀ i, (A i:ℝ)/i.factorial*(R:ℝ)^i ≤ (A m:ℝ)/m.factorial*(R:ℝ)^m := by
  let b (n : ℕ) := (A n:ℝ)/n.factorial
  have hf (n : ℕ) : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos _
  have ha (n : ℕ) : (0:ℝ)<A n := by exact_mod_cast hp n
  have hb (n : ℕ) : 0 < b n := div_pos (ha n) (hf n)
  have hunit (n : ℕ) : b n ≤ 1 := (div_le_one (hf n)).2 (by exact_mod_cast hfac n)
  have hsmall := log_egf_coeff_div_tendsto A c₂ (Eventually.of_forall hp) (h.mono fun _ hn => hn.2)
  apply large_peaks b hb hunit hsmall _ R₀ c d N hc
  intro ε hε
  have hratio := normalized_log_tendsto A c₁ c₂ h
  have he := hratio.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))
  filter_upwards [he,eventually_gt_atTop (1:ℕ)] with n hn hn1
  have hnR : (1:ℝ)<n := by exact_mod_cast hn1
  have hn0 : (0:ℝ)<n := by linarith
  have hL := Real.log_pos hnR
  have hl := (lt_div_iff₀ (mul_pos hn0 hL)).1 hn
  have hfup : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hfL := Real.log_le_log (hf n) hfup
  rw [Real.log_pow] at hfL
  dsimp only [b]
  rw [Real.log_div (ha n).ne' (hf n).ne']
  nlinarith only [hl,hfL]

end Ascent.Growth
