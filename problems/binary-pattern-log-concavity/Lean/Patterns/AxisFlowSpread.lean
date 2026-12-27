import Patterns.WeightedRows

/-!
# Mean and variance from consecutive binomial orders

The argument uses three neighboring binomial orders at
the same tiling index. All expressions before normalization
are linear in the sequence. In particular they commute
with weighted sums of branches of the renewal.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {ι : Type*} {f : ℕ → ℝ} {s : ℕ}

def firstMoment (f : ℕ → ℝ) (s : ℕ) := ((s:ℝ)+1)*f (s+1)

def freeMean (f : ℕ → ℝ) (s : ℕ) := firstMoment f s / f s

def spread (f : ℕ → ℝ) (s : ℕ) :=
  freeMean f s * (freeMean f (s+1)+1-freeMean f s)

def around (f : ℕ → ℝ) (s : ℕ) (x : ℝ) :=
  ((s:ℝ)+1)*firstMoment f (s+1) + (1-2*x)*firstMoment f s + x^2*f s

theorem mean_mul (hf : 0 < f s) : freeMean f s*f s = firstMoment f s :=
  div_mul_cancel₀ _ hf.ne'

theorem around_eq (hf : 0 < f s) (hg : 0 < f (s+1)) (x : ℝ) :
    around f s x = (spread f s+(freeMean f s-x)^2)*f s := by
  have hh : freeMean f (s+1)*(freeMean f s*f s) = ((s:ℝ)+1)*firstMoment f (s+1) := by
    rw [mean_mul hf,firstMoment,mul_left_comm,mean_mul hg]
  rw [around,← hh,← mean_mul hf,spread]
  ring

theorem around_lower (hf : 0 < f s) (hg : 0 < f (s+1)) (h : 0 ≤ spread f s) (x : ℝ) :
    0 ≤ around f s x := by
  rw [around_eq hf hg]
  positivity

theorem around_sum (A : Finset ι) (F : ι → ℕ → ℝ) (s : ℕ) (x : ℝ) :
    around (∑ i ∈ A, F i) s x = ∑ i ∈ A, around (F i) s x := by
  simp only [around,firstMoment,sum_apply,mul_sum,sum_add_distrib]

theorem around_scale (f : ℕ → ℝ) (s : ℕ) (x z : ℝ) :
    around (z • f) s x = z * around f s x := by
  simp only [around,firstMoment,Pi.smul_apply,smul_eq_mul]
  ring

end Patterns.Weighted.AxisFlow
