import Patterns.ParityDecay

/-! The full sharp constants are strictly increasing, including
the exceptional first column for two even sections. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

def sharp (u v : Bool) (k : ℕ) : ℝ := ((k:ℝ)+2)*(1-worst u v k)

private def ideal (u v : Bool) (k : ℕ) : ℝ := ((k:ℝ)+2)*(1-baseRatio (size u v k))

private def correction (u v : Bool) (k : ℕ) : ℝ :=
  ((k:ℝ)+2)*baseRatio (size u v k)/((size u v k:ℝ)+2)^2

private theorem ideal_step (u v : Bool) (k : ℕ) :
    ideal u v k < ideal u v (k+1) := by
  cases u <;> cases v <;> norm_num [ideal,size,baseRatio] <;>
    field_simp <;> rw [← sub_pos] <;> ring_nf <;> positivity

private theorem correction_step (u v : Bool) (h : (u && v) = false) (k : ℕ) :
    correction u v (k+1) ≤ correction u v k := by
  cases u <;> cases v <;> simp at h <;> norm_num [correction,size,baseRatio] <;>
    field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private theorem sharp_eq (u v : Bool) (h : (u && v) = false) (k : ℕ) :
    sharp u v k=ideal u v k-correction u v k*
      (((size u v k:ℝ)+2)^2*penalty (size u v k)) := by
  simp only [sharp,worst,h,Bool.false_eq_true,ite_false,ideal,correction]
  field_simp
  ring

theorem sharp_strictMono (u v : Bool) : StrictMono (sharp u v) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hi := ideal_step u v k
  cases h : (u && v)
  · have he : size u v (k+1)=size u v k+2 := by unfold size; omega
    rw [sharp_eq _ _ h,sharp_eq _ _ h]
    have hd := penalty_decreases (size u v k)
    rw [show (size u v k:ℝ)+4=(size u v (k+1):ℝ)+2 by rw [he]; push_cast; ring,
      ← he] at hd
    have hc := mul_le_mul (correction_step _ _ h k) hd
      (mul_nonneg (sq_nonneg _) (penalty_pos _).le)
      (show 0 ≤ correction u v k from div_nonneg
        (mul_nonneg (by positivity) (base_pos _).le) (sq_nonneg _))
    linarith only [hi,hc]
  · simpa [sharp,worst,h,ideal] using hi

end Patterns.Parity
