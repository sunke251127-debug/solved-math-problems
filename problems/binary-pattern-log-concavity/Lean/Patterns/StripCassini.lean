import Patterns.StripMinor

/-! Two-step weighted Cassini bounds for the whole short strip.
Keep both endpoint terms, including the complete first row. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

variable (m : Model) (p s n : ℕ)

def defect (i a : ℕ) :=
  row m p s n (i+1) a^2-row m p s n i a*row m p s n (i+2) a

def endpoint (a : ℕ) :=
  m.boundary*row m p s n 1 a-m.z*row m p s n 0 (a+p)

variable (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
include hp hb

theorem defect_zero (a : ℕ) :
    row m p s n 0 a * endpoint m p s n a ≤ defect m p s n 0 a := by
  have h := spread_left m p s n hp hb (by omega : 0 ≤ s+1) a
  rw [defect,endpoint,advance]
  linarith only [h,congrArg (row m p s n 1 a * ·) (start m p s n a)]

theorem defect_one (a : ℕ) :
    -m.z*row m p s n 0 (a+p)*endpoint m p s n a ≤ defect m p s n 1 a := by
  have h := spread_left m p s n hp hb (by omega : 1 ≤ s+1) a
  have g := spread_right m p s n hp hb (by omega : 0 ≤ s+1) a
  have r := minor m p s n hp hb (by omega : 0 ≤ s+1) (by omega : a ≤ a+p)
  rw [defect,endpoint,advance m p s n 1,advance m p s n 0]
  rw [advance m p s n 0] at h
  have ht := congrArg (fun x => m.z*row m p s n 1 (a+p)*x) (start m p s n a)
  linarith only [h,mul_le_mul_of_nonneg_left g m.hz,
    mul_le_mul_of_nonneg_left r (mul_nonneg m.hz m.hb),ht]

theorem defect_step (i a : ℕ) (hi : i+2 ≤ s+1) :
    m.z^2*defect m p s n i (a+p) ≤ defect m p s n (i+2) a := by
  have h := spread_left m p s n hp hb hi a
  have g := spread_right m p s n hp hb (by omega : i+1 ≤ s+1) a
  unfold defect
  rw [advance m p s n (i+2) a,advance m p s n (i+1) a,advance m p s n i a]
  rw [advance m p s n (i+1) a,advance m p s n i a] at h
  linarith only [h,mul_le_mul_of_nonneg_left g m.hz]

theorem defect_even (i a : ℕ) (hi : 2*i ≤ s+1) :
    m.z^(2*i)*row m p s n 0 (a+p*i)*endpoint m p s n (a+p*i) ≤
    defect m p s n (2*i) a := by
  induction i generalizing a with
  | zero => simpa using defect_zero m p s n hp hb a
  | succ i ih =>
    rw [Nat.mul_succ] at hi ⊢
    refine le_trans ?_ (defect_step m p s n hp hb _ _ hi)
    rw [Nat.mul_succ p i,show a+(p*i+p)=a+p+p*i by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_left (ih (a+p) (by omega)) (sq_nonneg m.z)]

theorem defect_odd (i a : ℕ) (hi : 2*i+1 ≤ s+1) :
    -m.z^(2*i+1)*row m p s n 0 (a+p*i+p)*endpoint m p s n (a+p*i) ≤
    defect m p s n (2*i+1) a := by
  induction i generalizing a with
  | zero => simpa using defect_one m p s n hp hb a
  | succ i ih =>
    rw [Nat.mul_succ,show 2*i+2+1=2*i+1+2 by omega] at hi ⊢
    refine le_trans ?_ (defect_step m p s n hp hb _ _ hi)
    rw [Nat.mul_succ p i,show a+(p*i+p)=a+p+p*i by omega,pow_add _ (2*i+1)]
    linarith only [mul_le_mul_of_nonneg_left (ih (a+p) (by omega)) (sq_nonneg m.z)]

end Patterns.Weighted.Strip
