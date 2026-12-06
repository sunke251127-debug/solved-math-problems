import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ascent.Growth

open Real

private theorem log_tangent_four (x : ℝ) (hx : 0 < x) :
    log x ≤ x / 4 + 2 := by
  have h := log_le_sub_one_of_pos (show 0 < x / 4 by positivity)
  rw [log_div hx.ne' (by norm_num)] at h
  have hFour := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  linarith

/-- The logarithmic optimization in the upper bound, uniformly for all
fractions u=t/n of repeated positions. -/
theorem upper_entropy (n u : ℝ) (hn : 1 < n) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-u) * log (1 + n*u^2) ≤ log n - 2*log (log n) + 11 := by
  let L := log n
  have hn0 : 0 < n := by linarith
  have hL : 0 < L := log_pos hn
  have hLn : L^2 ≤ 2*n := by
    have h := Real.pow_div_factorial_le_exp L hL.le 2
    norm_num at h
    simpa [L, Real.exp_log hn0] using (show L ^ 2 ≤ 2 * exp L by linarith)
  have hU : 0 < 1+u*L := by positivity
  have h1 : 1+n*u^2 ≤ 2*n*(1+u*L)^2/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    nlinarith [mul_nonneg hn0.le (mul_nonneg hu hL.le), mul_nonneg hn0.le (sq_nonneg (u*L))]
  have hpos : 0 < 1+n*u^2 := by positivity
  have hlog := Real.log_le_log hpos h1
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hn0.ne', Real.log_pow, Real.log_pow] at hlog
  change log (1 + n*u^2) ≤ log 2 + L + 2 * log (1+u*L) - 2 * log L at hlog
  have h2 : log (2 : ℝ) ≤ 1 := by
    exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hnonneg : 0 ≤ log (1+u*L) := log_nonneg (by nlinarith [mul_nonneg hu hL.le])
  have hA := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hu')
  have hB := mul_le_mul_of_nonneg_left (log_tangent_four L hL) hu
  have hC := log_tangent_four (1+u*L) hU
  have hD := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu')
  change (1-u) * log (1 + n*u^2) ≤ L - 2*log L + 11
  nlinarith only [hA, hB, hC, hD, mul_nonneg hu hnonneg, hu']

/-- The logarithmic lower bound for the integer pool construction. The
hypotheses on k,m are the ordinary ceiling and floor inequalities. -/
theorem lower_pool (n m k : ℝ) (hL : 1 ≤ log n) (hn : 0 < n) (hm : 1 ≤ m)
    (hk : log n ≤ k) (hk' : k ≤ 2*log n)
    (hfit : m*(k+4) ≤ n) (hcover : n ≤ (m+1)*(k+4)) :
    n*log n - 2*n*log (log n) - 35*n ≤ m*k * log (m/k) := by
  let L := log n
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < k := by linarith
  have hmk : m*k ≤ n := by nlinarith
  have hx : 0 ≤ log L := Real.log_nonneg hL1
  have h24 : 0 ≤ log (24 : ℝ) := Real.log_nonneg (by norm_num)
  have h24' : log (24 : ℝ) ≤ 23 := by
    exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)).trans (by norm_num)
  have hsq : L^2 ≤ 2*n := by
    have h := Real.pow_div_factorial_le_exp L hL0.le 2
    norm_num at h
    simpa [L, Real.exp_log hn] using (show L ^ 2 ≤ 2 * exp L by linarith)
  have hsmall : L ≤ n := by
    dsimp [L]
    linarith [Real.log_le_sub_one_of_pos hn]
  have hmkL := mul_le_mul_of_nonneg_left hk hm0.le
  have hgap := mul_le_mul_of_nonneg_right hcover hL0.le
  have hkL := mul_le_mul_of_nonneg_right hk' hL0.le
  have hdeficit : (n-m*k)*L ≤ 12*n := by
    nlinarith only [hgap, hkL, hmkL, hmk, hsq, hsmall]
  have hcap : n ≤ 12*m*L := calc
    n ≤ (m+1)*(k+4) := hcover
    _ ≤ (2*m)*(6*L) := by
      apply mul_le_mul <;> nlinarith
    _ = _ := by ring
  have hcap' : n*k ≤ 24*m*L^2 := calc
    n*k ≤ (12*m*L)*(2*L) := by
      apply mul_le_mul hcap hk' hk0.le (by positivity)
    _ = _ := by ring
  have hratio : n/(24*L^2) ≤ m/k := by
    apply (div_le_div_iff₀ (by positivity) hk0).2
    nlinarith
  have hlog := Real.log_le_log (show 0 < n/(24*L^2) by positivity) hratio
  rw [Real.log_div hn.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at hlog
  change L - (log 24 + 2 * log L) ≤ log (m/k) at hlog
  have ha := mul_le_mul_of_nonneg_left hlog (mul_nonneg hm0.le hk0.le)
  have hb := mul_le_mul_of_nonneg_left h24' hn.le
  have hc := mul_nonneg (sub_nonneg.mpr hmk) hx
  have hd := mul_nonneg (sub_nonneg.mpr hmk) h24
  change n*L - 2*n*log L - 35*n ≤ m*k * log (m/k)
  nlinarith only [ha, hb, hc, hd, hdeficit]

/-- Binomial upper bound by evaluating one term of the binomial theorem
at positive weight n/M. This remains sharp when s is much smaller than n. -/
theorem weighted_choose (M s : ℕ) (n : ℝ) (hn : 0 < n) (hM : 0 < M)
    (hs : s ≤ M) :
    log (M.choose s : ℝ) ≤ n + s*log (M/n) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let w := n / M
  have hw : 0 < w := div_pos hn hM'
  have hchoose : 0 < (M.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hsum : w^s * ((M.choose s : ℕ) : ℝ) ≤ (w+1)^M := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    apply Finset.single_le_sum (f := fun i : ℕ => w^i * (M.choose i : ℝ))
    · intro i _
      positivity
    · exact Finset.mem_range.mpr (by omega)
  have hlog := Real.log_le_log (mul_pos (pow_pos hw _) hchoose) hsum
  rw [Real.log_mul (pow_pos hw _).ne' hchoose.ne', Real.log_pow, Real.log_pow] at hlog
  have hwlog : log w = -log ((M : ℝ)/n) := by
    dsimp [w]
    rw [Real.log_div hn.ne' hM'.ne', Real.log_div hM'.ne' hn.ne']
    ring
  rw [hwlog] at hlog
  have hlogw := log_le_sub_one_of_pos (show 0 < w+1 by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlogw hM'.le
  have hwM : (M : ℝ)*w = n := by
    dsimp [w]
    field_simp
  nlinarith

/-- An explicit upper bound for the binomial coefficient in the run encoding.
The continuous parameter u is the fraction of repetitions, t/n. -/
theorem upper_choose (n t : ℕ) (hn : 1 < n) (ht : t ≤ n) :
    log (((t+2)*(t+4)+n).choose (n-t-2) : ℝ) ≤
      n*log n - 2*n*log (log n) + 27*n := by
  let M := (t+2)*(t+4)+n
  let s := n-t-2
  let N : ℝ := n
  let T : ℝ := t
  have hN1 : 1 < N := by dsimp [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hTN : T ≤ N := by dsimp [T,N]; exact_mod_cast ht
  let u := T/N
  have hu : 0 ≤ u := div_nonneg hT hN.le
  have hu1 : u ≤ 1 := (div_le_one hN).2 hTN
  have hTu : u*N = T := div_mul_cancel₀ _ hN.ne'
  have hsN : (s : ℝ) ≤ N-T := by
    dsimp [s,N,T]
    rw [← Nat.cast_sub ht]
    exact_mod_cast Nat.sub_le (n-t) 2
  have hM : 0 < M := by dsimp [M]; omega
  have hsM : s ≤ M := by dsimp [s,M]; omega
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hMcast : (M : ℝ) = (T+2)*(T+4)+N := by simp [M,T,N]
  have hratio : (M:ℝ)/N ≤ 16*(1+N*u^2) := by
    apply (div_le_iff₀ hN).2
    rw [hMcast]
    have hsquared := congrArg (fun a : ℝ => a^2) hTu
    dsimp at hsquared
    nlinarith [sq_nonneg T]
  have hlog := Real.log_le_log (div_pos (by exact_mod_cast hM) hN) hratio
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have h16 : log (16:ℝ) ≤ 15 := by
    exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)).trans (by norm_num)
  have hnn : 0 ≤ log (1+N*u^2) := log_nonneg (by nlinarith [mul_nonneg hN.le (sq_nonneg u)])
  have hS1 := mul_le_mul_of_nonneg_left hlog hs
  have hS2 := mul_le_mul_of_nonneg_left h16 hs
  have hS3 := mul_le_mul_of_nonneg_right hsN hnn
  have hU := mul_le_mul_of_nonneg_left (upper_entropy N u hN1 hu hu1) hN.le
  have hU' : N*(1-u) = N-T := by nlinarith
  rw [← mul_assoc, hU'] at hU
  have hW := weighted_choose M s N hN hM hsM
  change log (M.choose s : ℝ) ≤ N*log N - 2*N*log (log N) + 27*N
  nlinarith only [hW, hS1, hS2, hS3, hU, hsN, hT]

/-- Every factor in the falling-factorial ratio is at least m/k. -/
theorem pow_ratio_le_choose (m k : ℕ) (hkm : k ≤ m) :
    ((m : ℝ)/k)^k ≤ (m.choose k : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hk : k = 0
      · subst k
        simp
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hmk : k ≤ m := Nat.le_of_succ_le_succ hkm
      have hmk' : (k : ℝ) ≤ m := by exact_mod_cast hmk
      have hr : ((m : ℝ)+1)/(k+1) ≤ (m:ℝ)/k := by
        apply (div_le_div_iff₀ (by positivity) hk0).2
        nlinarith
      have hp := pow_le_pow_left₀ (show 0 ≤ ((m : ℝ)+1)/(k+1) by positivity) hr k
      have hprod := mul_le_mul_of_nonneg_right (hp.trans (ih m hmk))
        (show 0 ≤ ((m : ℝ)+1)/(k+1) by positivity)
      have heq : ((m : ℝ)+1)*(m.choose k : ℝ) =
          ((m+1).choose (k+1) : ℝ)*((k:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq m k
      have hquot : (m.choose k : ℝ)*(((m : ℝ)+1)/(k+1)) = ((m+1).choose (k+1) : ℝ) := by
        rw [← mul_div_assoc, div_eq_iff (by positivity)]
        linarith only [heq, mul_comm (m.choose k : ℝ) ((m:ℝ)+1)]
      simpa only [Nat.cast_succ, pow_succ, hquot] using hprod

/-- Explicit two-sided growth bounds, from the finite binomial upper and
lower bounds in the run and pool constructions. No asymptotic estimate of
factorials is required. -/
theorem log_bounds_of_counts (n A m k t : ℕ)
    (hn : 1 < n) (hLn : 1 ≤ log (n:ℝ)) (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m)
    (hklo : log (n:ℝ) ≤ k) (hkhi : (k:ℝ) ≤ 2*log n)
    (hfit : m*(k+4) ≤ n) (hcover : n ≤ (m+1)*(k+4)) (ht : t ≤ n)
    (hlower : (m.choose k)^m ≤ A)
    (hupper : A ≤ 2^(6*n) * ((t+2)*(t+4)+n).choose (n-t-2)) :
    n*log n - 2*n*log (log n) - 35*n ≤ log (A:ℝ) ∧
    log (A:ℝ) ≤ n*log n - 2*n*log (log n) + 33*n := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc0 : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hL := lower_pool n m k hLn hn0 (by exact_mod_cast hm)
    hklo hkhi (by exact_mod_cast hfit) (by exact_mod_cast hcover)
  have hr := Real.log_le_log (pow_pos (div_pos hm0 hk0) k) (pow_ratio_le_choose m k hkm)
  rw [Real.log_pow] at hr
  have hLo : (m.choose k : ℝ)^m ≤ A := by exact_mod_cast hlower
  have hR := Real.log_le_log (pow_pos hc0 _) hLo
  rw [Real.log_pow] at hR
  have hA : (0:ℝ)<A := lt_of_lt_of_le (pow_pos hc0 _) hLo
  have hs : n-t-2 ≤ (t+2)*(t+4)+n := by omega
  have hC : (0:ℝ) < ((t+2)*(t+4)+n).choose (n-t-2) := by exact_mod_cast Nat.choose_pos hs
  have hUp : (A:ℝ) ≤ (2:ℝ)^(6*n)*(((t+2)*(t+4)+n).choose (n-t-2) : ℝ) := by
    exact_mod_cast hupper
  have hU := Real.log_le_log hA hUp
  rw [Real.log_mul (by positivity) hC.ne', Real.log_pow] at hU
  push_cast at hU
  have hbin := upper_choose n t hn ht
  have h2 : log (2:ℝ) ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  constructor
  · nlinarith only [hL, hR, mul_le_mul_of_nonneg_left hr hm0.le]
  · nlinarith only [hU, hbin, mul_le_mul_of_nonneg_left h2 hn0.le]

/-- Canonical integer parameters of the pool construction, valid at every
length beyond an explicit logarithmic threshold. -/
theorem pool_parameters (n : ℕ) (hL : 72 ≤ log (n:ℝ)) :
    ∃ m k : ℕ, 0 < k ∧ k ≤ m ∧ log (n:ℝ) ≤ k ∧ (k:ℝ) ≤ 2*log n ∧
      m*(k+4) ≤ n ∧ n ≤ (m+1)*(k+4) := by
  have hn : 0 < n := by
    by_contra! hc
    have : n = 0 := by omega
    norm_num [this] at hL
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let L := log (n:ℝ)
  have h72 : 72 ≤ L := hL
  have hL0 : 0 ≤ L := by linarith
  let k := ⌈L⌉₊
  let m := n/(k+4)
  have hk : L ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < L+1 := Nat.ceil_lt_add_one hL0
  have hk2 : (k:ℝ) ≤ 2*L := by linarith
  have hk0 : 0 < k := by
    by_contra! hc
    have : k = 0 := by omega
    rw [this, Nat.cast_zero] at hk
    linarith
  have hcubic : L^3 ≤ 6*n := by
    have h := Real.pow_div_factorial_le_exp L hL0 3
    norm_num at h
    simpa [L, Real.exp_log hn'] using (show L^3 ≤ 6 * exp L by linarith)
  have hk4 : (k : ℝ)+4 ≤ 3*L := by linarith
  have hmul := mul_le_mul hk2 hk4 (show 0 ≤ (k:ℝ)+4 by positivity)
    (show 0 ≤ 2*L by positivity)
  have hfit0 : (k:ℝ)*((k:ℝ)+4) ≤ (n:ℝ) := by
    nlinarith only [hcubic, hmul, mul_nonneg (sub_nonneg.mpr h72) (sq_nonneg L),
      sq_nonneg L]
  have hfitNat : k*(k+4) ≤ n := by exact_mod_cast hfit0
  have hp : 0 < k+4 := by omega
  have hkm : k ≤ m := (Nat.le_div_iff_mul_le hp).2 hfitNat
  refine ⟨m,k,hk0,hkm,hk,hk2,Nat.div_mul_le_self _ _,?_⟩
  simpa only [Nat.add_mul, Nat.one_mul] using (Nat.lt_div_mul_add (a := n) hp).le

/-- For every sufficiently large n, the finite estimates alone force the
claimed second-order term with absolute, explicit error constants. -/
theorem log_asymptotic_of_binomial_bounds (n A : ℕ) (hn : 1 < n)
    (hLn : 72 ≤ log (n:ℝ))
    (hlo : ∀ m k : ℕ, 0 < k → k ≤ m → m*(k+4) ≤ n → (m.choose k)^m ≤ A)
    (hup : ∃ t ≤ n, A ≤ 2^(6*n)*((t+2)*(t+4)+n).choose (n-t-2)) :
    n*log n - 2*n*log (log n) - 35*n ≤ log (A:ℝ) ∧
    log (A:ℝ) ≤ n*log n - 2*n*log (log n) + 33*n := by
  obtain ⟨m,k,hk,hkm,hkl,hkh,hfit,hcover⟩ := pool_parameters n hLn
  obtain ⟨t,ht,hU⟩ := hup
  exact log_bounds_of_counts n A m k t hn (by linarith) (lt_of_lt_of_le hk hkm) hk hkm
    hkl hkh hfit hcover ht (hlo m k hk hkm hfit) hU

/-- A one-sided interface for a verified pool injection, independent
of any upper estimate. -/
theorem lower_asymptotic_of_pool_count (n A : ℕ) (hn : 0 < n) (hLn : 72 ≤ log (n:ℝ))
    (hlo : ∀ m k : ℕ, 0 < k → k ≤ m → m*(k+4) ≤ n → (m.choose k)^m ≤ A) :
    n*log n - 2*n*log (log n) - 35*n ≤ log (A:ℝ) := by
  obtain ⟨m,k,hk,hkm,hkl,hkh,hfit,hcover⟩ := pool_parameters n hLn
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hc : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hL := lower_pool n m k (by linarith) hn0 (by exact_mod_cast hm) hkl hkh
    (by exact_mod_cast hfit) (by exact_mod_cast hcover)
  have hR := Real.log_le_log (pow_pos (div_pos hm0 hk0) k) (pow_ratio_le_choose m k hkm)
  rw [Real.log_pow] at hR
  have hC : (m.choose k : ℝ)^m ≤ A := by exact_mod_cast hlo m k hk hkm hfit
  have hU := Real.log_le_log (pow_pos hc m) hC
  rw [Real.log_pow] at hU
  nlinarith only [hL, hU, mul_le_mul_of_nonneg_left hR hm0.le]

open Filter
open scoped Topology

private theorem log_lengths_tendsto :
    Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A bounded linear error in the second-order expansion gives the
leading logarithmic limit. -/
theorem normalized_log_tendsto (A : ℕ → ℕ) (c d : ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      n*log n - 2*n*log (log n) - c*n ≤ log (A n : ℝ) ∧
      log (A n : ℝ) ≤ n*log n - 2*n*log (log n) + d*n) :
    Tendsto (fun n : ℕ => log (A n : ℝ)/((n:ℝ)*log n)) atTop (𝓝 1) := by
  have hsmall' : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall := hsmall'.comp log_lengths_tendsto
  have hinv := (show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from
    tendsto_inv_atTop_zero).comp log_lengths_tendsto
  have hlim (a : ℝ) : Tendsto
      (fun n : ℕ => 1-2*(log (log n)/log n) + a*(log n)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub (hsmall.const_mul 2)).add (hinv.const_mul a))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-c)) (hlim d)
  · filter_upwards [h, eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hnR : (1:ℝ)<n := by exact_mod_cast hn1
    have hn0 : (0:ℝ)<n := by linarith
    have hL := log_pos hnR
    calc
      _ = ((n:ℝ)*log n-2*n*log (log n)-c*n)/(n*log n) := by
        field_simp [hn0.ne', hL.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hn.1 (mul_nonneg hn0.le hL.le)
  · filter_upwards [h, eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hnR : (1:ℝ)<n := by exact_mod_cast hn1
    have hn0 : (0:ℝ)<n := by linarith
    have hL := log_pos hnR
    calc
      _ ≤ ((n:ℝ)*log n-2*n*log (log n)+d*n)/(n*log n) :=
        div_le_div_of_nonneg_right hn.2 (mul_nonneg hn0.le hL.le)
      _ = _ := by
        field_simp [hn0.ne', hL.ne']

/-- The n-th logarithmic mean of the exponential generating function's
coefficients tends to minus infinity; exponentiating gives root limit zero. -/
theorem log_egf_coeff_div_tendsto (A : ℕ → ℕ) (c : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < A n)
    (h : ∀ᶠ n : ℕ in atTop, log (A n : ℝ) ≤ n*log n - 2*n*log (log n) + c*n) :
    Tendsto (fun n : ℕ => log ((A n:ℝ)/n.factorial)/(n:ℝ)) atTop atBot := by
  apply tendsto_atBot.2
  intro b
  have hLL := (Real.tendsto_log_atTop.comp log_lengths_tendsto).eventually_ge_atTop ((c+1-b)/2)
  filter_upwards [h, hp, hLL, eventually_gt_atTop (0:ℕ)] with n hn hA hll hn'
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn'
  have hA0 : (0:ℝ)<A n := by exact_mod_cast hA
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfac := Real.log_le_log (div_pos (pow_pos hn0 n) hf) (Real.pow_div_factorial_le_exp n hn0.le n)
  rw [Real.log_div (pow_pos hn0 n).ne' hf.ne', Real.log_pow, Real.log_exp] at hfac
  rw [Real.log_div hA0.ne' hf.ne']
  apply (div_le_iff₀ hn0).2
  change (c+1-b)/2 ≤ log (log (n:ℝ)) at hll
  nlinarith only [hn,hfac,mul_le_mul_of_nonneg_right hll hn0.le]

/-- Positive real n-th root, expressed using log and exp. -/
noncomputable def positiveRoot (n : ℕ) (x : ℝ) := exp (log x/(n:ℝ))

theorem positiveRoot_pos (n : ℕ) (x : ℝ) : 0 < positiveRoot n x := exp_pos _

theorem positiveRoot_pow (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    (positiveRoot n x)^n = x := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have heq : (n:ℝ)*(log x/n) = log x := by field_simp
  rw [positiveRoot, ← Real.exp_nat_mul, heq, Real.exp_log hx]

theorem egf_root_tendsto_zero (A : ℕ → ℕ) (c : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < A n)
    (h : ∀ᶠ n : ℕ in atTop, log (A n : ℝ) ≤ n*log n - 2*n*log (log n) + c*n) :
    Tendsto (fun n : ℕ => positiveRoot n ((A n:ℝ)/n.factorial)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (log_egf_coeff_div_tendsto A c hp h)

end Ascent.Growth
