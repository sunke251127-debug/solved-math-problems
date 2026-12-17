import Patterns.ParityRatio

/-! The sharp correction on a compact interval. In the odd-odd
case the correction has the other sign and vanishes at equal lengths. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

variable {d : ℕ} {q : ℝ}

theorem boost_nn (d : ℕ) (hq : 0 ≤ q) : 0 ≤ boost d q := by
  unfold boost extra
  positivity

theorem boost_pos (d : ℕ) (hl : 0 < q) (hu : q < 1) : 0 < boost d q := by
  have hh : 0 < 1-q^2 := by nlinarith
  unfold boost extra
  positivity

theorem continuous_boost (d : ℕ) : ContinuousOn (boost d) (Set.Icc 0 1) := by
  have hb : Continuous (fun z : ℝ => z^d*(1-z^2)^2) :=
    (continuous_id.pow _).mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)
  have hc : Continuous (fun z : ℝ => (1+z^d*z^2)^2) :=
    (continuous_const.add ((continuous_id.pow _).mul (continuous_id.pow 2))).pow 2
  refine hb.continuousOn.div hc.continuousOn ?_
  intro z hz
  have he : (0:ℝ) ≤ z := hz.1
  positivity

private theorem optimizer (d : ℕ) :
    ∃ q : ℝ, q ∈ Set.Icc 0 1 ∧ IsMaxOn (boost d) (Set.Icc 0 1) q :=
  isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ (continuous_boost d)

def peak (d : ℕ) := Classical.choose (optimizer d)
def penalty (d : ℕ) := boost d (peak d)

theorem peak_nn (d : ℕ) : 0 ≤ peak d := (Classical.choose_spec (optimizer d)).1.1

theorem boost_le (d : ℕ) (hl : 0 ≤ q) (hu : q ≤ 1) : boost d q ≤ penalty d :=
  (Classical.choose_spec (optimizer d)).2 (show q ∈ Set.Icc 0 1 from ⟨hl,hu⟩)

theorem penalty_pos (d : ℕ) : 0 < penalty d :=
  (boost_pos d (q := 1/2) (by norm_num) (by norm_num)).trans_le
    (boost_le _ (by norm_num) (by norm_num))

theorem peak_lt (d : ℕ) : peak d < 1 := by
  apply lt_of_le_of_ne (Classical.choose_spec (optimizer d)).1.2
  intro h
  change peak d=1 at h
  have hp := penalty_pos d
  simp [penalty,h,boost,extra] at hp

theorem peak_pos (hd : 0 < d) : 0 < peak d := by
  apply lt_of_le_of_ne (peak_nn d)
  intro h
  have hp := penalty_pos d
  simp [penalty,← h,boost,extra,zero_pow hd.ne'] at hp

private theorem signed_le (u v : Bool) (k : ℕ) (hl : -1 < q) (hu : q < 1) :
    extra (sgn u*q^(size u v k)) q ≤
      if u && v then 0 else penalty (size u v k) := by
  have hh (d : ℕ) (s : ℝ) (hs : |s|=1) :
      extra (s*q^d) q ≤ penalty d := by
    rcases le_or_gt (s*q^d) 0 with h|h
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) (sq_nonneg _)) (penalty_pos d).le
    · have he : s*q^d=|q|^d := by rw [← abs_of_pos h,abs_mul,hs,one_mul,abs_pow]
      rw [he]
      have hx : extra (|q|^d) q = boost d |q| := by simp [boost,extra,sq_abs]
      rw [hx]
      exact boost_le _ (abs_nonneg _) (abs_le.mpr ⟨hl.le,hu.le⟩)
  by_cases he : (u && v)=true
  · simp only [Bool.and_eq_true] at he
    obtain ⟨rfl,rfl⟩ := he
    simp only [Bool.true_and,ite_true,sgn,size,Bool.toNat_true]
    have hp : 0 ≤ q^(2*k+1+1) := by
      rw [show 2*k+1+1=2*(k+1) by omega,pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  · rw [if_neg he]
    exact hh _ _ (by cases u <;> norm_num [sgn])

def chosen (u v : Bool) (k : ℕ) : ℝ :=
  if u && v then 0 else sgn u * peak (size u v k)

theorem chosen_range (u v : Bool) (k : ℕ) :
    -1 < chosen u v k ∧ chosen u v k < 1 := by
  have h₀ := peak_nn (size u v k)
  have h₁ := peak_lt (size u v k)
  unfold chosen sgn
  split_ifs <;> constructor <;> linarith

theorem signed_eq (u v : Bool) (k : ℕ) :
    let q := chosen u v k
    extra (sgn u*q^(size u v k)) q =
      if u && v then 0 else penalty (size u v k) := by
  cases u <;> cases v
  · simp [chosen,sgn,penalty,boost]
  · simp [chosen,sgn,penalty,boost]
  · simp only [chosen,sgn,size,Bool.toNat_true,Bool.toNat_false,Bool.true_and,
      Bool.false_eq_true,ite_true,ite_false,add_zero,penalty,boost,extra,neg_one_mul,neg_sq]
    rw [show -(-peak (2*k+1))^(2*k+1)=peak (2*k+1)^(2*k+1) by
      rw [pow_succ,pow_mul,neg_sq,← pow_mul,mul_neg,neg_neg,pow_succ]]
  · simp [chosen,sgn,extra,size]

def worst (u v : Bool) (k : ℕ) :=
  baseRatio (size u v k)*(1 + if u && v then 0 else penalty (size u v k))

theorem worst_pos (u v : Bool) (k : ℕ) : 0 < worst u v k := by
  refine mul_pos (base_pos _) ?_
  split
  · norm_num
  · exact add_pos zero_lt_one (penalty_pos _)

theorem test_worst (u v : Bool) (k : ℕ) :
    Test (mass u) (mass v) k (worst u v k) := by
  apply (word_iff_contrast u v k).mpr
  intro q hl hu
  exact mul_le_mul_of_nonneg_left (add_le_add_right (signed_le u v k hl hu) _) (base_pos _).le

def lengthRatio (u v : Bool) (k : ℕ) := fraction (chosen u v k)

theorem lengthRatio_pos (u v : Bool) (k : ℕ) : 0 < lengthRatio u v k :=
  fraction_pos (chosen_range _ _ _).1 (chosen_range _ _ _).2

theorem ratio_optimal (u v : Bool) (k : ℕ) :
    Relative.ratio (leading u v (lengthRatio u v k)) k = worst u v k := by
  rw [leading_ratio _ _ _ (lengthRatio_pos _ _ _),lengthRatio,
    contrast_fraction (chosen_range _ _ _).1]
  unfold worst
  rw [signed_eq]

end Patterns.Parity
