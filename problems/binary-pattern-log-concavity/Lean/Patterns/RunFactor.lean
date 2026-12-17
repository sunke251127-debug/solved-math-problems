import Patterns.RunLimit
import Patterns.RunFamily

/-! Exact factorization of the excess over a column limit. -/

noncomputable section
namespace Patterns.Weighted

private theorem factor_algebra (a b c x y z t u v : ℝ) (hb : 0 < b)
    (hx : 0 < x) (_hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (ht : 0 < t) (hv : 0 < v) :
    1 - ((t+1)*t*u*v^2*(c/z) / (t*u*v*(b/y))) / (t*u*v*(b/y) / (u*(a/x))) =
      1 - y^2*(t+1)*(a*c)/(t*x*z*b^2) := by
  rw [div_div_div_comm]
  field_simp

namespace RunProcess

theorem relative_eq (w : RunProcess) (n j s : ℕ) (hj : j ≤ s+1)
    (hn : 2*w.p*(s+1)*(s+2) ≤ n)
    (hb : 0 < row w.m w.p (s+1) n (j+1) 0) :
    w.relative (n:ℝ)⁻¹ j s =
      1 - mass w.m (j+1)^2 * (((s+1:ℕ):ℝ)+1) *
        (row w.m w.p s n j 0 * row w.m w.p (s+2) n (j+2) 0) /
        (((s+1:ℕ):ℝ) * mass w.m j * mass w.m (j+2) * row w.m w.p (s+1) n (j+1) 0 ^ 2) := by
  have hmax := (w.long_size j s hj).trans hn
  have hp : 0 < n := by omega
  have hu : 0 < (s.factorial:ℝ) * (n:ℝ)⁻¹^s := by
    have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
    positivity
  have hv : 0 < (n:ℝ)⁻¹ := by positivity
  unfold relative quotient
  rw [w.normalized n j s hp (by nlinarith),
    w.normalized n (j+2) (s+2) hp hmax,
    w.normalized n (j+1) (s+1) hp (by nlinarith)]
  rw [← factor_algebra _ _ _ _ _ _ _ _ _ hb (mass_pos _ _) (mass_pos _ _) (mass_pos _ _)
    hu (by positivity) hv]
  rw [Nat.factorial_succ (s+1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_succ (s+1), pow_succ _ (s+1), pow_succ _ s]
  ring

end RunProcess
namespace Family

variable (w : Family)

def process (hp : 2 ≤ w.a+w.b) : RunProcess := ⟨w.model,w.a+w.b,by simp [model],hp,
    by simp [model]; split <;> norm_num⟩

def weightFactor (k : ℕ) : ℝ :=
  ((k:ℝ)+w.model.degreeShift) * mass w.model (k-1+w.model.rowShift) *
    mass w.model (k+1+w.model.rowShift) / mass w.model (k+w.model.rowShift)^2

theorem weightFactor_pos (k : ℕ) (hk : 1 ≤ k) : 0 < w.weightFactor k :=
  div_pos (mul_pos (mul_pos (by have : 0 < k := hk; positivity)
    (mass_pos _ _)) (mass_pos _ _)) (pow_pos (mass_pos _ _) _)

theorem shifts (k : ℕ) :
    k+w.model.rowShift ≤ k+w.model.degreeShift+1 ∧
    k+w.model.degreeShift ≤ k+w.model.rowShift+1 := by
  have hr : w.model.rowShift ≤ 1 := by unfold model; simp; split <;> omega
  have hs : w.model.degreeShift ≤ 1 := by unfold model; simp; split <;> omega
  omega

theorem process_size (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) :
    2*(w.process hp).p*(k-1+w.model.degreeShift+1)*(k-1+w.model.degreeShift+2) ≤ n-w.offset := by
  rw [show k-1+w.model.degreeShift+1=k+w.model.degreeShift by omega,
    show k-1+w.model.degreeShift+2=k+w.model.degreeShift+1 by omega]
  unfold longStart at hn
  change 2*(w.a+w.b)*_ *_ ≤ _
  omega

private theorem raw (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) :
    (w.process hp).relative ((n-w.offset:ℕ):ℝ)⁻¹
        (k-1+w.model.rowShift) (k-1+w.model.degreeShift) =
      1 - mass w.model (k+w.model.rowShift)^2 * ((k:ℝ)+w.model.degreeShift+1) *
        (w.words n (k-1) * w.words n (k+1)) /
        (((k:ℝ)+w.model.degreeShift) * mass w.model (k-1+w.model.rowShift) *
          mass w.model (k+1+w.model.rowShift) * w.words n k ^ 2) := by
  have h0 : 1 ≤ n := by
    have hh := w.long_positive hp n k hk hn
    cases n with
    | zero => simp [words, count] at hh
    | succ => omega
  have ho : w.offset ≤ n := by unfold offset; split <;> omega
  have eq (l : ℕ) : w.words n l =
      row w.model (w.a+w.b) (l+w.model.degreeShift) (n-w.offset) (l+w.model.rowShift) 0 := by
    rw [w.words_eq_entry _ _ h0, entry, row_shift, if_pos ho]
  have hi := w.long_positive hp n k hk hn
  rw [eq] at hi
  have hj := (w.shifts (k-1)).1
  rw [RunProcess.relative_eq _ _ _ _ hj (w.process_size hp n k hk hn) (by
    rw [show k-1+w.model.degreeShift+1=k+w.model.degreeShift by omega,
      show k-1+w.model.rowShift+1=k+w.model.rowShift by omega]
    exact hi)]
  rw [show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega,
    show k-1+w.model.degreeShift+2=k+1+w.model.degreeShift by omega,
    show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.degreeShift+1=k+w.model.degreeShift by omega, Nat.cast_add k,
    eq, eq, eq]
  rfl

private theorem gap_fact (a b c x y z t : ℝ) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
    (t+1)*(1-a*c/b^2) - (1+t*(y^2-x*z)/y^2) =
      t*x*z/y^2 * (1-y^2*(t+1)*(a*c)/(t*x*z*b^2)) := by
  field_simp
  ring

def slopeFactor (useDegree : Bool) (k : ℕ) :=
  scale (w.correction useDegree) k * w.weightFactor k

theorem factorization (hp : 2 ≤ w.a+w.b) (useDegree : Bool) (n k : ℕ)
    (hk : 1 ≤ k) (hn : w.longStart k ≤ n) :
    w.gap useDegree n k - column w.model (w.correction useDegree) k =
      w.slopeFactor useDegree k * (w.process hp).relative ((n-w.offset:ℕ):ℝ)⁻¹
        (k-1+w.model.rowShift) (k-1+w.model.degreeShift) := by
  have h : 0 < (k:ℝ)+w.model.degreeShift := by have : 0 < k := hk; positivity
  rw [w.raw hp n k hk hn]
  unfold slopeFactor weightFactor gap column gamma
  rw [det_eq _ k hk, mul_assoc (scale _ _) (_/_), ← gap_fact _ _ _ _ _ _ _
    (w.long_positive hp n k hk hn) (mass_pos _ _) (mass_pos _ _) (mass_pos _ _) h]
  rw [mul_sub (scale _ _), ← mul_assoc (scale _ _) (_+1)]
  unfold scale correction
  cases useDegree
  · simp only [Bool.false_eq_true, if_false]
    rw [show (k:ℝ)+w.model.degreeShift+1=(k:ℝ)+1+w.model.degreeShift by ring,
      div_mul_cancel₀ _ (by positivity)]
  · simp [div_self (show (k:ℝ)+1 ≠ 0 by positivity)]

end Family
end Patterns.Weighted
