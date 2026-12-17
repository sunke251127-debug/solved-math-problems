import Patterns.ConvOuter

/-! Local quantitative convolution. A lower bound on each normalized
deficit is transported using the actual conditional law of the split.
Only values at the fixed total under consideration are required. -/

noncomputable section
open Finset
namespace Patterns.Conv

/-- A lower bound on the normalized deficit at i+1, without division by
a count. The coefficient u is free if the successor and its product vanish. -/
def Step (s c : ℝ) (a : ℕ → ℝ) (i : ℕ) (u : ℝ) : Prop :=
  normRatio c (i+s+2) * (a i*a (i+2)) ≤ (1-u)*a (i+1)^2

/-- At a terminal point the entire increment goes to the other row. -/
def joint (a b u v : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if a (i+1) = 0 then v j else if b (j+1) = 0 then u i else parallelSum (u i) (v j)

/-- An arbitrary lower factor together with the residual upper deficit. -/
def GaugeStep (D : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) (i : ℕ) (u : ℝ) : Prop :=
  normRatio c (D (i+2)) * (a i*a (i+2)) ≤ (1-u)*a (i+1)^2

variable {D E : ℕ → ℝ} {s t c r : ℝ} {a b p u v : ℕ → ℝ} {n i j : ℕ}

private theorem blank (ha : ∀ k, 0 ≤ a k) (h : IntervalRow a)
    (hi : a i = 0) {l : ℕ} (hil : i ≤ l) (hl : a l ≠ 0) : EmptyBefore a (i+1) := by
  intro k hk
  by_contra e
  have hpos := h (show k ≤ i by omega) hil (lt_of_le_of_ne (ha k) (Ne.symm e))
    (lt_of_le_of_ne (ha l) (Ne.symm hl))
  exact hpos.ne hi.symm

private theorem zero_outer (h : Split a b n r p) (hij : i+j=n)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (ia : IntervalRow a) (ib : IntervalRow b)
    (hz : a i * b j = 0) : outer D E c a b p i j = 0 := by
  rcases mul_eq_zero.mp hz with e|e
  · by_cases z : p (i+1) = 0
    · simp [outer,e,z]
    have f (k : ℕ) (hk : i ≤ k) : a k = 0 := by
      by_contra hne
      exact z (h.left _ (by omega) (blank ha ia e hk hne))
    simp [outer,e,f (i+1) (by omega),f (i+2) (by omega)]
  · by_cases z : p i = 1
    · simp [outer,e,z]
    have f (k : ℕ) (hk : j ≤ k) : b k = 0 := by
      by_contra hne
      apply z
      apply h.right i (by omega)
      rw [show n+1-i=j+1 by omega]
      exact blank hb ib e hk hne
    simp [outer,e,f (j+1) (by omega),f (j+2) (by omega)]

private theorem joint_sq (hu : 0 ≤ u i) (hv : 0 ≤ v j) (x y : ℝ)
    (hx : a (i+1) = 0 → x = 0) (hy : b (j+1) = 0 → y = 0) :
    joint a b u v i j * (x+y)^2 ≤ u i*x^2 + v j*y^2 := by
  unfold joint
  split
  · rename_i hz
    simp [hx hz]
  split
  · rename_i hz
    simp [hy hz]
  exact parallelSum_sq hu hv x y

set_option maxHeartbeats 600000 in
private theorem cell (h : Split a b n r p) (hij : i+j=n)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (ia : IntervalRow a) (ib : IntervalRow b)
    (hu : 0 ≤ u i) (hv : 0 ≤ v j)
    (step : 0 < a i → 0 < b j → GaugeStep D c a i (u i) ∧ GaugeStep E c b j (v j)) :
    outer D E c a b p i j + r^2 * (joint a b u v i j * (a i*b j)) ≤ r^2 * (a i*b j) := by
  rcases (mul_nonneg (ha i) (hb j)).eq_or_lt with e|hpos
  · rw [zero_outer h hij ha hb ia ib e.symm, ← e]
    simp
  obtain ⟨ha',hb'⟩ := step (pos_of_mul_pos_left hpos (hb j)) (pos_of_mul_pos_right hpos (ha i))
  let x := p (i+1) * a (i+1) * b j
  let y := (1-p i) * a i * b (j+1)
  have bal : x+y=r*a i*b j := h.balance i j hij
  have hq := joint_sq hu hv x y (a := a) (b := b)
    (fun hz => by simp [x,hz]) (fun hz => by simp [y,hz])
  rw [bal] at hq
  have hs : (x+y)^2=(r*a i*b j)^2 := congrArg (fun z : ℝ => z^2) bal
  unfold GaugeStep at ha' hb'
  have h₁ := mul_le_mul_of_nonneg_right ha' (sq_nonneg (p (i+1)*b j))
  have h₂ := mul_le_mul_of_nonneg_right hb' (sq_nonneg ((1-p i)*a i))
  apply le_of_mul_le_mul_right _ hpos
  dsimp [x,y] at hq hs
  unfold outer
  linarith only [h₁,h₂,hq,hs]

/-- The lower row contributes an average of parallel sums, the upper
row a weighted sum of reciprocal ratio bounds. -/
theorem weighted_convolve (hd : Gauge c D) (he : Gauge c E) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ia : IntervalRow a) (ib : IntervalRow b)
    (hu : ∀ i ≤ n, 0 ≤ u i) (hv : ∀ j ≤ n, 0 ≤ v j)
    (step : ∀ i j, i+j=n → 0 < a i → 0 < b j →
      GaugeStep D c a i (u i) ∧ GaugeStep E c b j (v j)) :
    weighted a b (fun i j => normRatio c (D i+E j)) (n+2) * convolve a b n ≤
      (1-weighted a b (joint a b u v) n / convolve a b n) * convolve a b (n+1)^2 := by
  rcases (convolve_nn ha hb n).eq_or_lt with e|hn
  · rw [← e]
    simp [sq_nonneg]
  let q := convolve a b (n+1) / convolve a b n
  have hq : q * convolve a b n = convolve a b (n+1) := div_mul_cancel₀ _ hn.ne'
  obtain ⟨p,h⟩ := exists_split ha hb ia ib hn hq
  have ho := h.outer_le hd he hc ha hb
  have hsum : (∑ i ∈ range (n+1), outer D E c a b p i (n-i)) +
      q^2 * weighted a b (joint a b u v) n ≤ q^2 * convolve a b n := by
    rw [weighted, convolve, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact cell h (by omega) ha hb ia ib (hu i hle) (hv _ (Nat.sub_le n i))
      (step i (n-i) (by omega))
  have hle := (add_le_add_left ho (q^2*weighted a b (joint a b u v) n)).trans hsum
  rw [← hq]
  calc
    _ ≤ (q^2*convolve a b n - q^2*weighted a b (joint a b u v) n)*convolve a b n :=
      mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hle) hn.le
    _ = _ := by field_simp

/-- The transported lower bound, averaged over splits one row below the
column under test. Only supported splits of n are used. The parameter c can be
chosen afresh for each total. -/
theorem local_convolve (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ia : IntervalRow a) (ib : IntervalRow b)
    (hu : ∀ i ≤ n, 0 ≤ u i) (hv : ∀ j ≤ n, 0 ≤ v j)
    (step : ∀ i j, i+j=n → 0 < a i → 0 < b j → Step s c a i (u i) ∧ Step t c b j (v j)) :
    Step (s+t) c (convolve a b) n (weighted a b (joint a b u v) n / convolve a b n) := by
  have hh := weighted_convolve (linearGauge_valid hs hc1) (linearGauge_valid ht hc1)
    hc ha hb ia ib hu hv (n := n)
  have e : weighted a b (fun i j => normRatio c (linearGauge s i+linearGauge t j)) (n+2) =
      normRatio c (n+(s+t)+2)*convolve a b (n+2) := by
    rw [weighted,convolve,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    have he : linearGauge s i + linearGauge t (n+2-i) = n+(s+t)+2 := by
      unfold linearGauge
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [he]
  rw [e] at hh
  unfold Step
  rw [mul_comm (convolve a b n), ← mul_assoc]
  apply hh
  intro i j hij hi hj
  have h := step i j hij hi hj
  unfold GaugeStep linearGauge
  unfold Step at h
  simp only [Nat.cast_add,Nat.cast_ofNat,add_right_comm (i:ℝ) 2 s,add_right_comm (j:ℝ) 2 t]
  exact h

/-- A pointwise lower bound on the joint deficit is inherited by the sum. -/
theorem local_floor {w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ia : IntervalRow a) (ib : IntervalRow b)
    (hu : ∀ i ≤ n, 0 ≤ u i) (hv : ∀ j ≤ n, 0 ≤ v j)
    (step : ∀ i j, i+j=n → 0 < a i → 0 < b j → Step s c a i (u i) ∧ Step t c b j (v j))
    (hw : ∀ i j, i+j=n → 0 < a i → 0 < b j → w ≤ joint a b u v i j)
    (hw1 : w ≤ 1) : Step (s+t) c (convolve a b) n w := by
  have H := local_convolve hs ht hc hc1 ha hb ia ib hu hv step
  unfold Step at H ⊢
  rcases (convolve_nn ha hb n).eq_or_lt with e|hn
  · rw [← e,zero_mul,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hw1) (sq_nonneg _)
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_left
  apply (le_div_iff₀ hn).mpr
  rw [convolve, weighted, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  rcases (ha i).eq_or_lt with e|hp
  · simp [← e]
  rcases (hb (n-i)).eq_or_lt with e|hq
  · simp [← e]
  exact mul_le_mul_of_nonneg_right (hw _ _ (by omega) hp hq) (mul_pos hp hq).le

end Patterns.Conv
