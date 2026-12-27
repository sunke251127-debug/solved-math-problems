import Patterns.UniformDegree

/-!
# Marking a single dimer

At activity zero no dimer is present. The difference from this baseline
is bounded by marking one dimer, paying z once and keeping the remaining
row at the original activity. No comparison of two positive ratios is needed.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Finset

variable {Z : ℝ} (m : Model Z) {p s n r a t : ℕ}

def idle : Model Z := {m with z := 0, hz := le_rfl, hz' := m.hz.trans m.hz'}

theorem baseline (p s n r a : ℕ) : row (idle m) p s n r a ≤ row m p s n r a := by
  induction r generalizing a with
  | zero => simp only [row,le_refl]
  | succ r ih =>
    cases r with
    | zero => simp only [row,idle,le_refl]
    | succ r =>
      refine le_trans ?_ (step_le m p s n (r+1) a)
      rw [row (idle m) p s n (r+1+1)]
      have he : (idle m).z = 0 := rfl
      rw [he,zero_mul,add_zero]
      exact sum_le_sum fun i _ => ih _

def extra (p s n r a : ℕ) := row m p s n r a - row (idle m) p s n r a

theorem extra_nonneg (p s n r a : ℕ) : 0 ≤ extra m p s n r a :=
  sub_nonneg.mpr (baseline m p s n r a)

theorem extra_step (p s n r a : ℕ) :
    extra m p s n (r+2) a =
      block p (extra m p s n (r+1)) a + m.z * row m p s n r (a+p) := by
  have he : (idle m).z = 0 := rfl
  unfold block extra
  rw [row m p s n (r+2),row (idle m) p s n (r+2),he,zero_mul,add_zero,sum_sub_distrib]
  ring

theorem delete (p s n r a : ℕ) :
    extra m p s n (r+2) a ≤ ((r:ℝ)+1) * m.z * row m p s n r (a+p) := by
  induction r generalizing a with
  | zero =>
    rw [extra_step]
    simp [block,extra,row,idle]
  | succ r ih =>
    have hb : block p (extra m p s n (r+2)) a ≤
        ((r:ℝ)+1) * m.z * row m p s n (r+1) (a+p) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_le m p s n r (a+p))
        (mul_nonneg (by positivity) m.hz))
      unfold block
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [show a+p+i+1 = a+i+1+p by omega]
      exact ih _
    rw [extra_step,Nat.cast_succ]
    linarith only [hb]

theorem inactive (h : n < a+p) (s r : ℕ) : extra m p s n r a = 0 := by
  match r with
  | 0 | 1 => simp [extra,row,idle]
  | r+2 =>
    have hh := delete m p s n r a
    rw [outside m h,mul_zero] at hh
    exact le_antisymm hh (extra_nonneg m _ _ _ _ _)

end Patterns.Weighted.Uniform
