import Patterns.EventualDifference
import Patterns.NestedRows

/-! Two or more nested extra patterns give eventual polynomial columns.
The leading coefficient depends on the shortest extra pattern alone. -/

open Filter Topology
noncomputable section
namespace Patterns.Nested.Chain

variable (p : Chain)

def alpha (u : Bool) (k : ℕ) : ℝ :=
  (if u then 1 else (p.width 0 : ℝ)) * (p.width 0 : ℝ)^k

def beta (u : Bool) : ℕ → ℝ
  | 0 => if u then 0 else 1
  | k+1 => p.alpha u k

private theorem band_lead (u : Bool) (l : ℕ) (z : ℝ) (k i j : ℕ) (hj : j ≤ k)
    (h : Lead (k-j) (fun n => p.B u l z n (k-j)) (p.beta u (k-j))) :
    Lead (k-j) (fun n => p.band u l z n k i j) (z^j * p.beta u (k-j)) := by
  apply ((h.delay (p.width i)).scale (z^j)).congr
  filter_upwards [eventually_ge_atTop (p.width i)] with n hn
  simp only [band, hn, hj, and_self, if_true]

private theorem band_tail (u : Bool) (l : ℕ) (z : ℝ) (k i j : ℕ) (hj : 2 ≤ j)
    (h : ∀ s ≤ k, Lead s (fun n => p.B u l z n s) (p.beta u s)) :
    Lead k (fun n => p.band u l z n (k+1) i j) 0 := by
  by_cases he : j ≤ k+1
  · exact (p.band_lead u l z _ i j he (h _ (by omega))).weaken (by omega)
  · simpa [band, he] using Lead.zero k

private theorem sum_tail (u : Bool) (l : ℕ) (z : ℝ) (k : ℕ)
    (h : ∀ s ≤ k, Lead s (fun n => p.B u l z n s) (p.beta u s)) (r : ℕ) :
    Lead k (fun n => ∑ i ∈ Finset.range r,
      (p.band u l z n (k+1) (i+1+1) (i+1+1+1) - p.band u l z n (k+1) (i+1+1) (i+1+1))) 0 := by
  induction r with
  | zero => simpa using Lead.zero k
  | succ r ih =>
    simp only [Finset.sum_range_succ]
    simpa only [sub_self, add_zero] using ih.add
      ((p.band_tail u l z k (r+1+1) (r+1+1+1) (by omega) h).sub
        (p.band_tail u l z k (r+1+1) (r+1+1) (by omega) h))

private theorem A_advance (u : Bool) (l : ℕ) (z : ℝ) (k : ℕ)
    (h : ∀ s ≤ k, Lead s (fun n => p.B u (l+2) z n s) (p.beta u s))
    (hB : Lead (k+1) (fun n => p.B u (l+2) z n (k+1)) (p.alpha u k)) :
    Lead (k+1) (fun n => p.A u (l+2) z n (k+1)) (p.alpha u (k+1)) := by
  -- The contributions with exactly one shift have equal leading
  -- coefficients and cancel. All shifts by at least two have lower degree.
  have hd := hB.diff_delay (p.width 0)
  have hb (i : ℕ) := p.band_lead u (l+2) z (k+1) i 1 (by omega)
    (h _ (by omega))
  have hi := (hb 0).sub (hb 1)
  rw [Nat.add_one_sub_one, sub_self] at hi
  have hc := ((hd.add hi).add (p.band_tail u (l+2) z k 1 2 (by omega) h)).add
    (p.sum_tail u (l+2) z k h l)
  have hmass : (p.width 0 : ℝ) * p.alpha u k = p.alpha u (k+1) := by
    simp only [alpha, pow_succ]
    ring
  simp only [add_zero, hmass] at hc
  rw [Lead]
  apply hc.congr
  filter_upwards [eventually_ge_atTop (p.width 0)] with n hn
  rw [diff, A_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : p.band u (l+2) z n (k+1) 0 0 = p.B u (l+2) z (n-p.width 0) (k+1) := by
    simp [band, hn]
  rw [h0]
  ring

theorem AB_lead (u : Bool) (l : ℕ) (z : ℝ) (k : ℕ) :
    Lead k (fun n => p.A u (l+2) z n k) (p.alpha u k) ∧
      Lead k (fun n => p.B u (l+2) z n k) (p.beta u k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      constructor
      · rw [Lead]
        filter_upwards [eventually_ge_atTop (p.width 0)] with n hn
        rw [A_zero, min_eq_right hn]
        cases u <;> simp [alpha]
      · simp [Lead, B_zero, beta]
    | succ k =>
      have hB : Lead (k+1) (fun n => p.B u (l+2) z n (k+1)) (p.alpha u k) := by
        rw [Lead]
        apply (ih k (by omega)).1.congr
        filter_upwards with n
        rw [diff, B_succ, add_sub_cancel_right]
      exact ⟨p.A_advance u l z k (fun i hi => (ih i (by omega)).2) hB, hB⟩

def shift (base u : Bool) : ℕ := if base && u then 1 else 0

/-- Multiply the leading coefficient by (k+shift)!. -/
def mass : Bool → Bool → ℕ → ℝ
  | true, false, k => ((p.width 0 : ℝ)+1) * (p.width 0 : ℝ)^k
  | false, true, 0 => 1
  | false, true, k+1 => ((p.width 0 : ℝ)+1) * (p.width 0 : ℝ)^k
  | _, _, k => (p.width 0 : ℝ)^k

theorem mass_pos (base u : Bool) (k : ℕ) : 0 < p.mass base u k := by
  have hw : 0 < (p.width 0 : ℝ) := by exact_mod_cast (show 0 < p.width 0 from p.hp)
  cases base <;> cases u <;> cases k <;> simp only [mass] <;> positivity

private theorem mass_step (base u : Bool) (l : ℕ) (z : ℝ) (k : ℕ) :
    Lead (k+shift base u) (fun n => p.count base u (l+2) z (n+1) k) (p.mass base u k) := by
  have h := p.AB_lead u l z k
  cases base <;> cases u
  · simp only [shift, Bool.false_and, Bool.false_eq_true, if_false, Nat.add_zero, mass, count_up]
    cases k with
    | zero => simpa [beta] using h.2
    | succ k =>
      simpa [beta, alpha, pow_succ, mul_comm] using
        ((p.AB_lead false l z k).1.raise.add h.2)
  · have e (n : ℕ) := p.count_opposite true (l+2) n k z
    simp only [Bool.not_true] at e
    simp only [e, shift, Bool.false_and, Bool.false_eq_true, if_false, Nat.add_zero]
    convert h.1.add h.2 using 1
    cases k <;> simp [alpha, beta, mass]
    ring
  · have e (n : ℕ) := p.count_opposite false (l+2) n k z
    simp only [Bool.not_false] at e
    simp only [e, shift, Bool.and_false, Bool.false_eq_true, if_false, Nat.add_zero]
    convert h.1.add h.2 using 1
    cases k <;> simp [alpha, beta, mass]
    ring
  · simpa [shift, count_down, alpha, beta, mass] using
      h.1.raise.add (p.AB_lead true l z (k+1)).2

/-- The eventual difference is constant. No spacing assumption on
the thresholds, or sign assumption on the weight, is necessary. -/
theorem count_difference (base u : Bool) (l : ℕ) (z : ℝ) (k : ℕ) :
    Lead (k+shift base u) (fun n => p.count base u (l+2) z n k) (p.mass base u k) := by
  apply ((p.mass_step base u l z k).delay 1).congr
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.sub_add_cancel hn]

theorem count_leading (base u : Bool) (l : ℕ) (z : ℝ) (k : ℕ) :
    Tendsto (fun n => p.count base u (l+2) z n k / (n : ℝ)^(k+shift base u)) atTop
      (𝓝 (p.mass base u k / ((k+shift base u).factorial : ℝ))) :=
  (p.count_difference base u l z k).tendsto

end Patterns.Nested.Chain
