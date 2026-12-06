import Ascent.Compression
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace Ascent.Inflation

open PowerSeries

/-- One nonempty run has generating series z/(1-z). -/
noncomputable def runWeight : PowerSeries ℚ := (invOneSubPow ℚ 1).val * X

theorem runWeight_mul_one_sub : runWeight * (1-X) = X := by
  have h := (invOneSubPow ℚ 1).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at h
  calc
    _ = ((invOneSubPow ℚ 1).val * (1-X)) * X := by unfold runWeight; ring
    _ = X := by rw [h,one_mul]

private theorem weight_pow (k : Nat) :
    runWeight^k = (invOneSubPow ℚ k).val * X^k := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ,ih,invOneSubPow_add,Units.val_mul,pow_succ]
    unfold runWeight
    ring

private theorem coeff_run (n k : Nat) :
    coeff (n+1) (runWeight^(k+1)) = (n.choose k : ℚ) := by
  rw [weight_pow,coeff_mul_X_pow']
  by_cases hk : k ≤ n
  · rw [if_pos (by omega),invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,
      show k+(n+1-(k+1))=n by omega]
  · rw [if_neg (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

private theorem coeff_substitution (f : PowerSeries ℚ) (n : Nat) :
    coeff n (f.subst runWeight) = ∑ k ∈ Finset.range (n+1),
      coeff k f * coeff n (runWeight^k) := by
  classical
  have hz : PowerSeries.constantCoeff runWeight = 0 := by simp [runWeight]
  have hs : HasSubst runWeight := HasSubst.of_constantCoeff_zero hz
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · simp [smul_eq_mul]
  · intro k hk
    by_contra h
    have hg : ¬ k ≤ n := by simpa using h
    apply hk
    change coeff k f • coeff n (runWeight^k) = 0
    rw [weight_pow,coeff_mul_X_pow',if_neg hg,smul_zero]

noncomputable def ordinary : PowerSeries ℚ := PowerSeries.mk (fun n => (A n : ℚ))
noncomputable def compressed : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (Compression.compressedCount n : ℚ))

/-- The run expansion is genuine substitution in the ring of formal power series. -/
theorem ordinary_eq_subst : ordinary = compressed.subst runWeight := by
  apply PowerSeries.ext
  intro n
  rw [coeff_substitution]
  cases n with
  | zero =>
    have h : A 0 = Compression.compressedCount 0 := by decide
    simpa [ordinary,compressed] using congrArg (fun k : Nat => (k:ℚ)) h
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [ordinary,compressed,coeff_mk,pow_zero,coeff_one, Nat.succ_ne_zero,if_false,
      mul_zero,add_zero,coeff_run]
    have h := Compression.count_binomial n
    exact_mod_cast (by simpa only [Nat.mul_comm] using h :
      A (n+1) = ∑ k ∈ Finset.range (n+1), Compression.compressedCount (k+1) * n.choose k)

end Ascent.Inflation
