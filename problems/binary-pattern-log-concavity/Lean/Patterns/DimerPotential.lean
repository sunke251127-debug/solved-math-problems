import Patterns.DimerMirror

/-! The double cumulative sum is a discrete potential. A single
prefix comparison yields the symmetric-shift criterion and log-concavity
after one summation. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Y : Coeffs}

def potential (Y : Coeffs) (i : ℕ) := (unitPart ⊛ unitPart ⊛ Y) (i+1)

theorem potential_eq (Y : Coeffs) (i : ℕ) :
    potential Y i=(unitPart ⊛ unitPart ⊛ Y) i+(unitPart ⊛ Y) i := by
  rw [potential,unit_step]

theorem potential_zero (Y : Coeffs) : potential Y 0=0 := by
  simp [potential_eq,convolve,unitPart]

theorem potential_step (Y : Coeffs) (i : ℕ) :
    potential Y (i+1)=potential Y i+(unitPart ⊛ Y) (i+1) := by
  rw [potential_eq Y (i+1)]
  rfl

theorem potential_mono (hy : ∀ i, 0 ≤ Y i) : Monotone (potential Y) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [potential_step]
  exact le_add_of_nonneg_right (convolve_nn unit_kernel.nn hy _)

theorem potential_laplace (Y : Coeffs) (i : ℕ) :
    mirror (potential Y) 1 i=2*potential Y i+Y i := by
  unfold mirror
  rw [potential_step Y i,unit_step Y i]
  cases i with
  | zero => simp [potential_zero,convolve,unitPart]
  | succ i => rw [Nat.add_sub_cancel,potential_step Y i]; ring

theorem Slope.prefix (hs : Slope Y) (hy : ∀ i, 0 ≤ Y i) :
    Precedes Y (unitPart ⊛ Y) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j; exact le_rfl
  have hj : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have ht := hs i j hij
  simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
  apply le_of_mul_le_mul_left _ hj
  have hk := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (hy j))
    (convolve_nn unit_kernel.nn hy j)
  linarith only [ht,mul_le_mul_of_nonneg_right hh (mul_nonneg (hy i) hk)]

theorem potential_order (hp : Precedes Y (unitPart ⊛ Y)) (hy : ∀ i, 0 ≤ Y i) :
    Precedes Y (potential Y) := by
  have h := hp.product unit_kernel
  rw [Length.comm Y,Length.comm _ unitPart] at h
  have hl := convolve_nn unit_kernel.nn hy
  have hu := convolve_nn unit_kernel.nn hl
  intro i j hij
  rw [potential_eq,potential_eq]
  have hm := hp i j hij
  rcases (hl i).eq_or_lt with he|he
  · have hz : (unitPart ⊛ unitPart ⊛ Y) i=0 := by
      have hv : Monotone (unitPart ⊛ Y) := monotone_nat_of_le_succ fun n => by
        rw [unit_step]; exact le_add_of_nonneg_right (hy n)
      refine sum_eq_zero fun t _ => ?_
      rw [show (unitPart ⊛ Y) (i-t)=0 from le_antisymm
        ((hv (Nat.sub_le _ _)).trans_eq he.symm) (hl _),mul_zero]
    linarith only [hm,hz,congrArg (fun x => Y j*x) hz,mul_nonneg (hy i) (hu j)]
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left (h i j hij) (hy i),
    mul_le_mul_of_nonneg_right hm (hu i),mul_le_mul_of_nonneg_left hm (hl i)]

theorem potential_mirror (hp : Precedes Y (unitPart ⊛ Y)) (hy : ∀ i, 0 ≤ Y i) (d : ℕ) :
    Precedes (mirror (potential Y) d) (potential Y) := by
  apply (mirror_iff (potential_zero Y) (potential_mono hy)).mpr _ d
  intro i j hij
  rw [potential_laplace,potential_laplace]
  linarith only [potential_order hp hy i j hij]

theorem prefix_kernel (hp : Precedes Y (unitPart ⊛ Y)) (hy : ∀ i, 0 ≤ Y i) :
    Kernel (unitPart ⊛ Y) := by
  let Z := unitPart ⊛ Y
  have hn : ∀ i, 0 ≤ Z i := convolve_nn unit_kernel.nn hy
  have hm : Monotone Z := monotone_nat_of_le_succ fun n => by
    unfold Z; rw [unit_step]; exact le_add_of_nonneg_right (hy n)
  have ha (i j : ℕ) (hij : i ≤ j) : Z i*Z (j+1) ≤ Z (i+1)*Z j := by
    unfold Z
    rw [unit_step,unit_step]
    linarith only [hp i j hij]
  refine ⟨by simp [convolve,unitPart],hn,?_⟩
  intro i j d hij
  change Z i*Z (j+d) ≤ Z (i+d)*Z j
  rcases (hn i).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact mul_nonneg (hn _) (hn _)
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    apply le_of_mul_le_mul_left _ (h.trans_le (hm (Nat.le_add_right i d)))
    linarith only [mul_le_mul_of_nonneg_right (ha (i+d) (j+d) (by omega)) (hn i),
      mul_le_mul_of_nonneg_right ih (hn (i+d+1))]

end Patterns.Weighted.Dimer
