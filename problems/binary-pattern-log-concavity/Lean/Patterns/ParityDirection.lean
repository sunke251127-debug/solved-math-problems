import Patterns.ParityProfile

/-! The contrast is unsigned for two identical statistics, and it
points from 01 to 10 for a mixed pair. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

def orient (u v : Bool) (q : ℝ) := if u=v then |q| else sgn u*q

def target (u v : Bool) (K : ℕ) := if u && v then (0:ℝ) else peak (size u v (K-1))

def direction (u v : Bool) (n m : ℕ) :=
  orient u v (((m:ℝ)-n)/(m+n))

theorem base_increasing : StrictMono baseRatio := by
  apply strictMono_nat_of_lt_succ
  intro d
  unfold baseRatio
  push_cast
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem profile_edge (u v : Bool) (k : ℕ) : profile u v 0 k < worst u v k := by
  rw [profile_zero,worst]
  cases u
  · have he : size false v k=deg v k := by simp [size,deg]
    simp only [he,Bool.false_and,Bool.false_eq_true,ite_false]
    linarith only [mul_pos (base_pos (deg v k)) (penalty_pos (deg v k))]
  · have he := base_increasing (show deg v k < size true v k by simp [size,deg])
    apply he.trans_le
    split
    · simp
    · linarith only [mul_pos (base_pos (size true v k)) (penalty_pos (size true v k))]

private theorem negative_extra {q : ℝ} (hl : 0 < q) (hu : q < 1) {d : ℕ} (hd : 0 < d) :
    extra (-q^d) q < 0 := by
  have h : 0 < 1-q^2 := by nlinarith
  have ht := pow_lt_one₀ hl.le hu hd.ne'
  have hh : 0 < 1+-q^d*q^2 := by nlinarith [mul_pos h (pow_pos hl d)]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hl _)) (pow_pos h _)) (pow_pos hh _)

private theorem signed_unique (u v : Bool) (k : ℕ) {q : ℝ} (hl : 0 ≤ q) (hu : q < 1) :
    extra (sgn u*q^(size u v k)) q = (if u && v then 0 else penalty (size u v k)) ↔
      orient u v q=target u v (k+1) := by
  cases u
  · cases v <;> simp only [orient,target,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
      sgn,one_mul,Nat.add_sub_cancel,abs_of_nonneg hl] <;>
      exact max_iff hl hu.le
  · cases v
    · let d := size true false k
      have hd : 0 < d := by simp [d,size]
      simp only [orient,target,Bool.true_and,Bool.false_eq_true,ite_false,sgn,ite_true,
        neg_one_mul,Nat.add_sub_cancel,Bool.true_eq_false]
      change extra (-q^d) q=penalty d ↔ -q=peak d
      have he : extra (-q^d) q ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hl _)) (sq_nonneg _))
        (sq_nonneg _)
      exact iff_of_false (he.trans_lt (penalty_pos d)).ne
        ((neg_nonpos.mpr hl).trans_lt (peak_pos hd)).ne
    · let d := size true true k
      have hd : 0 < d := by simp [d,size]
      simp only [orient,target,Bool.true_and,ite_true,sgn,neg_one_mul,abs_of_nonneg hl]
      change extra (-q^d) q=0 ↔ q=0
      rcases hl.eq_or_lt with rfl|hq
      · simp [extra,zero_pow hd.ne']
      exact iff_of_false (negative_extra hq hu hd).ne hq.ne'

theorem profile_eq_iff (u v : Bool) (k : ℕ) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    profile u v x k=worst u v k ↔ orient u v (contrast x)=target u v (k+1) := by
  rcases hl.eq_or_lt with rfl|hx
  · apply iff_of_false (profile_edge u v k).ne
    have h := peak_lt (size u v k)
    have he := peak_nn (size u v k)
    unfold orient contrast target sgn
    simp only [Nat.add_sub_cancel,sub_zero,add_zero,div_one,abs_one]
    split_ifs <;> linarith
  rw [profile_pos _ _ hx,worst,mul_right_inj' (base_pos _).ne',add_right_inj]
  exact signed_unique u v k (div_nonneg (sub_nonneg.mpr hu) (by positivity)) (contrast_range hx).2

end Patterns.Parity
