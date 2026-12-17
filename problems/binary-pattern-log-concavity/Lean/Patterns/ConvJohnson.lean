import Patterns.ConvLocal

/-! Johnson (2017), Definition 1.2 and the convolution question after Lemma 5.1.
The bound on successive backward ratios needs strict positivity at every index.
All identities use only finite sums, so no probability normalization is needed. -/

noncomputable section
open Finset
namespace Patterns.Conv.Johnson

/-- The predecessor of index zero has weight zero. -/
def backward (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a n / a (n+1)

/-- Johnson's condition on a positive row. The sign and support hypotheses
are explicit arguments of the convolution theorem. -/
def Curvature (a : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ i, c ≤ backward a (i+1) - backward a i

private def dist (a : ℕ → ℝ) (c : ℝ) (i : ℕ) := backward a i / c

variable {a b : ℕ → ℝ} {c d : ℝ}

private theorem gain (hc : 0 < c) (h : Curvature a c) (i : ℕ) :
    dist a c i + 1 ≤ dist a c (i+1) := by
  have eq : (backward a i + c) / c = dist a c i + 1 := by
    rw [dist, add_div, div_self hc.ne']
  rw [← eq, dist]
  exact div_le_div_of_nonneg_right (by linarith only [h i]) hc.le

private theorem valid (hc : 0 < c) (h : Curvature a c) : Gauge 1 (dist a c) := by
  have hn (i : ℕ) : 0 ≤ dist a c i := by
    induction i with
    | zero => simp [dist, backward]
    | succ i ih => linarith only [gain hc h i, ih]
  refine ⟨hn 0, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · linarith only [gain hc h i, hn i]
  · linarith only [gain hc h i, hn i]
  · linarith only [gain hc h i, gain hc h (i+1), hn i]

private theorem cell (ha : ∀ i, 0 < a i) (hc : 0 < c) (h : Curvature a c)
    (i : ℕ) : GaugeStep (dist a c) 1 a i 0 := by
  have hd := (valid hc h).strict i
  rw [GaugeStep, sub_zero, one_mul, normRatio, div_mul_eq_mul_div,
      div_le_iff₀ (sub_pos.mpr hd)]
  calc
    _ = a (i+1)^2 * dist a c (i+1) := by
      simp only [dist, backward]
      have h1 := ha (i+1)
      have h2 := ha (i+2)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [gain hc h (i+1)]) (sq_nonneg _)

private theorem split_mean (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    weighted a b (fun i j => dist a c i + dist b d j) (n+1) =
      (1/c + 1/d) * convolve a b n := by
  rw [weighted, convolve, add_mul, mul_sum, mul_sum]
  simp_rw [add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp only [dist, backward, zero_div, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_add_right]
    have h1 := ha (i+1)
    simp only [div_eq_mul_inv]
    field_simp
  · rw [sum_range_succ]
    simp only [Nat.sub_self, dist, backward, zero_div, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega]
    change (b (n-i) / b (n-i+1)) / d * (a i * b (n-i+1)) = _
    have h1 := hb (n-i+1)
    simp only [div_eq_mul_inv]
    field_simp

private theorem full (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    0 < convolve a b n :=
  (convolve_pos_iff (fun i => (ha i).le) (fun j => (hb j).le)).mpr
    ⟨0, n, Nat.zero_add n, ha 0, hb n⟩

private theorem lower (hc : 0 < c) (hd : 0 < d)
    (A : Curvature a c) (B : Curvature b d) (i j : ℕ) :
    ((i+j : ℕ) : ℝ) ≤ dist a c i + dist b d j := by
  have bound {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (h : Curvature u r) (k : ℕ) :
      (k : ℝ) ≤ dist u r k := by
    induction k with
    | zero => simp [dist, backward]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (gain hr h k)
  rw [Nat.cast_add]
  exact add_le_add (bound hc A i) (bound hd B j)

private theorem mean_bound (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hc : 0 < c) (hd : 0 < d) (A : Curvature a c) (B : Curvature b d) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * convolve a b (n+1) ≤ (1/c+1/d)*convolve a b n := by
  rw [← split_mean ha hb n, weighted, convolve, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have hl := lower hc hd A B i (n+1-i)
  rw [Nat.add_sub_of_le hle] at hl
  exact mul_le_mul_of_nonneg_right hl (mul_pos (ha _) (hb _)).le

/-- The supporting line at t for x/(x-1), with no division by t-1. -/
private theorem support_line {x : ℝ} (hx : 1 < x) (t : ℝ) :
    t^2 - x ≤ (t-1)^2 * normRatio 1 x := by
  rw [normRatio, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hx)]
  nlinarith only [sq_nonneg (t-x)]

private theorem tangent (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hc : 0 < c) (hd : 0 < d) (A : Curvature a c) (B : Curvature b d)
    (n : ℕ) (t : ℝ) :
    t^2 * convolve a b (n+2) - (1/c+1/d)*convolve a b (n+1) ≤
      (t-1)^2 * weighted a b (fun i j => normRatio 1 (dist a c i + dist b d j)) (n+2) := by
  rw [← split_mean ha hb (n+1), convolve, weighted, weighted, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have hl := lower hc hd A B i (n+2-i)
  rw [Nat.add_sub_of_le hle] at hl
  have hx : 1 < dist a c i + dist b d (n+2-i) := by
    exact lt_of_lt_of_le (by exact_mod_cast (show 1 < n+2 by omega)) hl
  rw [← sub_mul, ← mul_assoc ((t-1)^2)]
  exact mul_le_mul_of_nonneg_right (support_line hx t) (mul_pos (ha _) (hb _)).le

private theorem from_local (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hc : 0 < c) (hd : 0 < d) (A : Curvature a c) (B : Curvature b d) (n : ℕ) :
    weighted a b (fun i j => normRatio 1 (dist a c i + dist b d j)) (n+2) *
      convolve a b n ≤ convolve a b (n+1)^2 := by
  have h := weighted_convolve (valid hc A) (valid hd B) zero_le_one
    (fun i => (ha i).le) (fun i => (hb i).le)
    (fun _ _ _ _ _ _ _ => ha _) (fun _ _ _ _ _ _ _ => hb _)
    (n := n) (u := fun _ => 0) (v := fun _ => 0)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun i j _ _ _ => ⟨cell ha hc A i, cell hb hd B j⟩)
  have he : weighted a b (joint a b (fun _ => 0) (fun _ => 0)) n = 0 := by
    simp [weighted, joint, parallelSum]
  simpa only [he, zero_div, sub_zero, one_mul] using h

private theorem combine {x y z s W : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : 0 < s) (hm : z < s*y) (hw : W*x ≤ y^2)
    (ht : ∀ t : ℝ, t^2*z - s*y ≤ (t-1)^2*W) :
    1/s ≤ y/z - x/y := by
  let t := s*y/z
  have hp : 0 < t-1 := sub_pos.mpr ((one_lt_div hz).mpr hm)
  have he : t*z = s*y := div_mul_cancel₀ _ hz.ne'
  have e : t^2*z - s*y = (t-1)*(s*y) := by
    rw [← he]
    ring
  have h : s*y*x ≤ (t-1)*y^2 := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (t^2*z - s*y)*x := by rw [e]; ring
      _ ≤ (t-1)^2*W*x := mul_le_mul_of_nonneg_right (ht t) hx.le
      _ ≤ (t-1)^2*y^2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = _ := by ring
  have h' : s*x ≤ (t-1)*y := by
    apply le_of_mul_le_mul_right _ hy
    convert h using 1 <;> ring
  have h'' := mul_le_mul_of_nonneg_right h' hz.le
  rw [show (t-1)*y*z = (s*y-z)*y by rw [← he]; ring] at h''
  field_simp
  linarith only [h'']

/-- Johnson's full-support convolution question. This includes the
initial difference at zero and makes no summability assumption. -/
theorem convolve_curvature (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hc : 0 < c) (hd : 0 < d) (A : Curvature a c) (B : Curvature b d) :
    Curvature (convolve a b) (1 / (1/c + 1/d)) := by
  have hs : 0 < 1/c + 1/d := by positivity
  intro i
  cases i with
  | zero =>
    rw [backward, backward, sub_zero, div_le_div_iff₀ hs (full ha hb 1), mul_comm _ (1/c+1/d)]
    simpa only [Nat.zero_add, Nat.cast_one] using mean_bound ha hb hc hd A B 0
  | succ n =>
    rw [backward, backward]
    have hm : convolve a b (n+2) < (1/c+1/d)*convolve a b (n+1) := by
      apply lt_of_lt_of_le _ (mean_bound ha hb hc hd A B (n+1))
      exact lt_mul_of_one_lt_left (full ha hb _) (by exact_mod_cast (show 1 < n+1+1 by omega))
    exact combine (full ha hb _) (full ha hb _) (full ha hb _) hs hm
      (from_local ha hb hc hd A B n) (tangent ha hb hc hd A B n)

/- A second proof uses the one-coordinate case of discrete Efron
monotonicity. We prove it here by comparing two conditional sums.
It does not use weighted_convolve or the tangent inequality. -/

private def moment (a b f : ℕ → ℝ) (n : ℕ) : ℝ :=
  weighted a b (fun i _ => f i) n

private theorem shift_moment (hb : ∀ i, 0 < b i) (a f : ℕ → ℝ) (n : ℕ) :
    weighted a b (fun i j => f i * backward b j) (n+1) = moment a b f n := by
  rw [weighted, sum_range_succ, Nat.sub_self, backward, mul_zero, zero_mul,
      add_zero, moment, weighted]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega, backward]
  have hp := hb (n-i+1)
  field_simp

private theorem decreasing_weights (U F R : ℕ → ℝ) (h : ∀ i, 0 ≤ U i)
    (hf : Monotone F) (hr : Antitone R) (s : Finset ℕ) :
    (∑ i ∈ s, F i * R i * U i) * (∑ i ∈ s, U i) ≤
    (∑ i ∈ s, F i * U i) * (∑ i ∈ s, R i * U i) := by
  have aux (i j : ℕ) : F i * R i * (U i * U j) + F j * R j * (U i * U j) ≤
      F i * R j * (U i * U j) + F j * R i * (U i * U j) := by
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (h i) (h j))
    rcases le_total i j with hij | hji
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf hij)) (sub_nonneg.mpr (hr hij))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf hji)) (sub_nonneg.mpr (hr hji))]
  have H (i j : ℕ) : F i * R i * U i * U j + U i * (F j * R j * U j) ≤
      F i * U i * (R j * U j) + R i * U i * (F j * U j) := by
    convert aux i j using 1 <;> ring
  have e := sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ => H i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at e
  linarith only [e]

private theorem efron (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hr : Monotone (backward b)) (f : ℕ → ℝ) (hf : Monotone f) (n : ℕ) :
    moment a b f n * convolve a b (n+1) ≤ moment a b f (n+1) * convolve a b n := by
  have h0 : weighted a b (fun _ j => backward b j) (n+1) = convolve a b n := by
    simpa only [one_mul, moment, weighted, convolve] using
      shift_moment hb a (fun _ => 1) n
  rw [← shift_moment hb a f n, ← h0]
  exact decreasing_weights (fun i => a i * b (n+1-i)) f (fun i => backward b (n+1-i))
    (fun i => (mul_pos (ha i) (hb _)).le) hf
    (fun _ _ h => hr (Nat.sub_le_sub_left h _)) (range (n+2))

private theorem flip (a b f : ℕ → ℝ) (n : ℕ) :
    moment b a f n = weighted a b (fun _ j => f j) n := by
  rw [moment, weighted, weighted]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n+1-1 = n by omega, show n-(n-i) = i by omega, mul_comm (b _) (a _)]

private def centered (a : ℕ → ℝ) (c : ℝ) (i : ℕ) : ℝ := dist a c i - i

private theorem center_id (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    (moment a b (centered a c) n + moment b a (centered b d) n) /
      convolve a b n = (1/c + 1/d) * backward (convolve a b) n - n := by
  have e : moment a b (centered a c) n + moment b a (centered b d) n =
      weighted a b (fun i j => dist a c i + dist b d j) n - n * convolve a b n := by
    rw [flip a b, moment, weighted, weighted, weighted, convolve, mul_sum,
        ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only [centered]
    rw [Nat.cast_sub hle]
    ring
  rw [e, sub_div, mul_div_cancel_right₀ _ (full ha hb n).ne']
  cases n with
  | zero => simp [backward, weighted, dist]
  | succ n => rw [split_mean ha hb, backward, mul_div_assoc]

private theorem score_mono (hc : 0 < c) (h : Curvature a c) :
    Monotone (backward a) ∧ Monotone (centered a c) := by
  constructor
  · exact monotone_nat_of_le_succ fun i => by linarith only [hc, h i]
  · apply monotone_nat_of_le_succ
    intro i
    rw [centered, centered, Nat.cast_add, Nat.cast_one]
    linarith only [gain hc h i]

/-- Independent derivation using conditional monotonicity for the two
centered backward ratios. -/
theorem curvature_via_monotonicity (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hc : 0 < c) (hd : 0 < d) (A : Curvature a c) (B : Curvature b d) :
    Curvature (convolve a b) (1 / (1/c + 1/d)) := by
  intro n
  obtain ⟨ra, fa⟩ := score_mono hc A
  obtain ⟨rb, fb⟩ := score_mono hd B
  have hsym (k : ℕ) : convolve b a k = convolve a b k := by
    simpa only [moment, weighted, one_mul, convolve] using flip a b (fun _ => 1) k
  have h1 := efron ha hb rb _ fa n
  have h2 := efron hb ha ra _ fb n
  rw [hsym, hsym] at h2
  have H := add_le_add h1 h2
  rw [← add_mul, ← add_mul, ← div_le_div_iff₀ (full ha hb n) (full ha hb (n+1)),
    center_id ha hb, center_id ha hb, Nat.cast_succ] at H
  rw [div_le_iff₀ (by positivity : 0 < 1/c+1/d)]
  linarith only [H]

end Patterns.Conv.Johnson
