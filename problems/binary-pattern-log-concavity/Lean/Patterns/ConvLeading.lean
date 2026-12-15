import Patterns.ConvBatch
import Patterns.WeightedFamily

/-! Fixed scores of any finite convolution. The factorial in each
leading term turns ordinary convolution into binomial convolution. -/

noncomputable section
open Filter Topology Finset
namespace Patterns.Conv

def massProduct (s t : ℕ) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ((k+s+t).choose (i+s) : ℝ) * A i * B (k-i)

def turan (A : ℕ → ℝ) (k : ℕ) := A (k-1) * A (k+1) - A k ^ 2

def gapLimit (s : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ((k+s : ℕ) : ℝ) * turan A k / A k ^ 2

structure Leading (s : ℕ) (a : ℕ → ℕ → ℝ) (A : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < A k
  limit : ∀ k, Tendsto (fun n => a n k / (n:ℝ)^(k+s)) atTop
    (𝓝 (A k / ((k+s).factorial : ℝ)))

namespace Leading
variable {s t : ℕ} {a b : ℕ → ℕ → ℝ} {A B : ℕ → ℝ}

theorem words (w : Weighted.Family) :
    Leading w.model.degreeShift w.words (fun k => Weighted.mass w.model (k+w.model.rowShift)) :=
  ⟨fun _ => Weighted.mass_pos _ _, w.words_leading⟩

theorem supported (ha : Leading s a A) (k : ℕ) : ∀ᶠ n in atTop, 0 < a n k := by
  have hp : 0 < A k / ((k+s).factorial : ℝ) :=
    div_pos (ha.pos _) (by exact_mod_cast Nat.factorial_pos _)
  filter_upwards [eventually_ge_atTop 1, (ha.limit k).eventually_const_lt hp] with n hn h
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (div_pos_iff_of_pos_right (pow_pos h₀ _)).mp h

private theorem combine (k i s t : ℕ) (hi : i ≤ k) (x y : ℝ) :
    x / ((i+s).factorial : ℝ) * (y / ((k-i+t).factorial : ℝ)) =
    ((k+s+t).choose (i+s) : ℝ) * x * y / ((k+(s+t)).factorial : ℝ) := by
  have hc : ((k+s+t).choose (i+s) : ℝ) * ((i+s).factorial : ℝ) *
      ((k-i+t).factorial : ℝ) = ((k+(s+t)).factorial : ℝ) := by
    rw [← Nat.add_assoc, show k-i+t=k+s+t-(i+s) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i+s ≤ k+s+t)
  have hp : 0 < ((i+s).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : 0 < ((k-i+t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hr : 0 < ((k+(s+t)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [← hc]
  ring

theorem product (ha : Leading s a A) (hb : Leading t b B) :
    Leading (s+t) (fun n => convolve (a n) (b n)) (massProduct s t A B) := by
  constructor
  · intro k
    apply sum_pos
    · intro i hi
      have : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (show i+s ≤ k+s+t by omega))
        (ha.pos i)) (hb.pos (k-i))
    · exact ⟨0,mem_range.mpr (by omega)⟩
  · intro k
    have sd (f : ℕ → ℝ) (v : ℝ) :
        (∑ i ∈ range (k+1), f i)/v = ∑ i ∈ range (k+1), f i/v := by
      simp only [div_eq_mul_inv, sum_mul]
    simp only [convolve, massProduct, sd]
    refine tendsto_finset_sum _ fun i hi => ?_
    have him : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← combine k i s t him]
    apply ((ha.limit i).mul (hb.limit (k-i))).congr'
    filter_upwards with n
    rw [div_mul_div_comm, ← pow_add, show i+s+(k-i+t)=k+(s+t) by omega]

theorem gap_tendsto (ha : Leading s a A) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => gap s (a n) k) atTop (𝓝 (gapLimit s A k)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  let q := j+s
  let v := ((q+1:ℕ) : ℝ)
  let u := (q.factorial : ℝ)
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : 0 < u := by dsimp [u]; exact_mod_cast Nat.factorial_pos q
  have hb := (ha.pos (j+1)).ne'
  have h₀ := ha.limit j
  have h₁ := ha.limit (j+1)
  have h₂ := ha.limit (j+2)
  have hq : j+1+s = q+1 := by dsimp [q]; omega
  have hq' : j+2+s = q+2 := by dsimp [q]; omega
  have hf₁ : ((q+1).factorial : ℝ) = v*u := by rw [Nat.factorial_succ, Nat.cast_mul]
  have hf₂ : ((q+2).factorial : ℝ) = (v+1)*(v*u) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hf₁, Nat.cast_add (q+1), Nat.cast_one]
  rw [hq, hf₁] at h₁
  rw [hq', hf₂] at h₂
  have hdiv := (h₀.mul h₂).div (h₁.pow 2)
    (pow_ne_zero 2 (div_ne_zero hb (mul_ne_zero hv.ne' hu.ne')))
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).sub hdiv).const_mul (v+1)
  rw [Weighted.gap_value _ _ _ _ _ hb hv hu] at hlim
  have hc : ((j+1 : ℕ) : ℝ)+s = v := by rw [← Nat.cast_add, hq]
  rw [gapLimit, turan, Nat.add_one_sub_one, hq,
    show ((q+1:ℕ) : ℝ) = v by rfl, show ∀ a b : ℝ, 1-v*(a-b)/b=1+v*(b-a)/b by
      intros; ring]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [gap, Nat.add_one_sub_one, hc]
  change (v+1)*(1-(a n j/(n:ℝ)^q)*(a n (j+2)/(n:ℝ)^(q+2)) /
    (a n (j+1)/(n:ℝ)^(q+1))^2) = _
  rw [normalized_ratio _ _ _ _ q hx]

theorem below (ha : Leading s a A) (k : ℕ) (hk : 1 ≤ k) (ht : 0 < turan A k) :
    ∀ᶠ n in atTop, 0 < a n k ∧ gap s (a n) k < 1 := by
  have h : gapLimit s A k < 1 := by
    unfold gapLimit
    have hp := ha.pos k
    exact sub_lt_self _ (by positivity)
  exact (ha.supported k).and ((ha.gap_tendsto k hk).eventually_lt_const h)

theorem above (ha : Leading s a A) (k : ℕ) (hk : 1 ≤ k) (ht : turan A k < 0) :
    ∀ᶠ n in atTop, 0 < a n k ∧ 1 < gap s (a n) k := by
  have h : 1 < gapLimit s A k := by
    have hkg : 0 < ((k+s:ℕ):ℝ) := by positivity
    unfold gapLimit
    linarith only [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hkg ht)
      (pow_pos (ha.pos k) 2)]
  exact (ha.supported k).and ((ha.gap_tendsto k hk).eventually_const_lt h)

end Leading
end Patterns.Conv
