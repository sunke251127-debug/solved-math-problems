import Patterns.FastMatrix
import Patterns.CutoffOptimal
import Patterns.WeightedThreeAll

/-! Effective finite-row estimates for the original two-pattern count. -/

noncomputable section
namespace Patterns.FibRow
open FastMatrix Weighted

private def family : Family := ⟨true,false,0,1,by decide,1,by norm_num,le_rfl⟩

private theorem entries (n k : ℕ) (hn : 1 ≤ n) :
    family.words n k = (wordCount n k:ℝ) := by
  rw [family.three_count rfl rfl n k hn,wordCount_eq_M n k hn]
  simp [Family.index,Family.model,Family.offset,family,Nat.add_assoc]

private theorem index_eq (k : ℕ) : family.index k=k+2 := by
  simp [Family.index,Family.model,Family.offset,family,Nat.add_assoc]

theorem corrected (n k e : ℕ) (hk : 7 ≤ k) (he : n=k+(k+3)/2+e) :
    1+(k:ℝ)*(-1:ℝ)^k/(Nat.fib (k+3):ℝ)^2+((k:ℝ)-4)/((e:ℝ)+1) ≤ scaledGap n k := by
  have hn : 1 ≤ n := by omega
  have hv : 0 < family.words n k := by
    rw [entries _ _ hn,Nat.cast_pos,wordCount_eq_M n k hn,diagonal_pos_iff]
    omega
  have hd : family.model.degreeShift=0 := rfl
  have hc : family.correction false=0 := by simp [Family.correction,hd]
  have h := family.weighted_three_correction rfl false n k e hn (by omega) hv
    (by rw [index_eq];omega) (by rw [index_eq,hd];omega)
  rw [column,family.three_gamma rfl rfl k (by omega),index_eq,hd,hc,
    pow_add (-1:ℝ) k 2,show (-1:ℝ)^2=1 by norm_num,Family.gap] at h
  have hs : scale 0 k=1 := by
    rw [scale,add_zero,div_self (by positivity)]
  simpa only [hs,one_mul,mul_one,Nat.cast_zero,add_zero,entries _ _ hn,
    Bool.false_eq_true,if_false,scaledGap] using h

theorem tail (n j m k : ℕ) (hj : j%2=1) (hjm : j ≤ m) (hm : 7 ≤ m)
    (hmk : m ≤ k) (hs : k ≤ (2*n-2)/3) :
    oddColumnConstant j + ((m:ℝ)-4)/((n:ℝ)-m-((m+3)/2:ℕ)+1) ≤ scaledGap n k := by
  let e := n-k-(k+3)/2
  have he : n=k+(k+3)/2+e := by unfold e; omega
  apply le_trans _ (corrected n k e (by omega) he)
  apply add_le_add
  · rcases (show k%2=0 ∨ k%2=1 by omega) with he'|ho
    · have hp : (-1:ℝ)^k=1 := by
        obtain ⟨u,rfl⟩ : ∃ u,k=2*u := ⟨k/2,by omega⟩
        rw [pow_mul];norm_num
      rw [hp]
      exact (oddColumnConstant_lt_one j (by omega)).le.trans (le_add_of_nonneg_right (by positivity))
    · have hp : (-1:ℝ)^k= -1 := by
        obtain ⟨u,rfl⟩ : ∃ u,k=2*u+1 := ⟨k/2,by omega⟩
        rw [pow_succ,pow_mul];norm_num
      have h := odd_sequence_minimum_on_cutoff oddColumnConstant
        (fun i hi _ => (oddColumnConstant_step i hi).le) j (by omega) k (by omega) ho
      rw [firstOddAtLeast,if_pos hj] at h
      simpa only [hp,mul_neg_one,neg_div,← sub_eq_add_neg,oddColumnConstant] using h
  · have h₀ : (7:ℝ) ≤ m := by exact_mod_cast hm
    have h₁ : (m:ℝ) ≤ k := by exact_mod_cast hmk
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    apply add_le_add_left
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    exact_mod_cast (show e+(m+3)/2+m ≤ n by omega)

private theorem square (n k : ℕ) (hn : 1 ≤ n) :
    (denom n 2 0 k:ℝ)=(wordCount n k:ℝ)^2 := by
  rw [denom,Int.cast_pow,Int.cast_natCast,FastMatrix.count_eq,wordCount_eq_M n k hn]
  rfl

private theorem numerator (n k : ℕ) (hn : 1 ≤ n) (hv : k ≤ (2*n-2)/3) :
    (numer n 2 0 k:ℝ)=scaledGap n k * (wordCount n k:ℝ)^2 := by
  have hp : 0 < (wordCount n k:ℝ) := by
    rw [Nat.cast_pos,wordCount_eq_M n k hn,diagonal_pos_iff]
    omega
  rw [numer,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_sub,
    square n k hn,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    FastMatrix.count_eq,FastMatrix.count_eq]
  simp only [scaledGap, Nat.add_zero,← wordCount_eq_M n _ hn]
  field_simp

theorem compare (n j k : ℕ) (hn : 1 ≤ n) (hj : j ≤ (2*n-2)/3) (hk : k ≤ (2*n-2)/3) :
    (0 < cross n 2 0 j k → scaledGap n j < scaledGap n k) ∧
    (cross n 2 0 j k < 0 → scaledGap n k < scaledGap n j) := by
  have h : (cross n 2 0 j k:ℝ) = (scaledGap n k-scaledGap n j)*
      ((wordCount n j:ℝ)^2*(wordCount n k:ℝ)^2) := by
    rw [cross,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      numerator n k hn hk,numerator n j hn hj,square n k hn,square n j hn]
    ring
  constructor
  · intro hp
    rw [← Int.cast_pos (R:=ℝ),h] at hp
    exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))
  · intro hp
    rw [← Int.cast_lt_zero (R:=ℝ),h] at hp
    exact sub_neg.mp (neg_of_mul_neg_left hp (by positivity))

/-- Clear the denominator for the comparison of column 11 with the tail bound. -/
def cap (n : ℕ) : ℤ :=
  ((987^2-13)*((n:ℤ)-48)+28*987^2)*denom n 2 0 11 -
     987^2*((n:ℤ)-48)*numer n 2 0 11

private theorem cap_pos (n : ℕ) (hn : 49 ≤ n) : 0 < cap n := by
  have hd : Conv.Differences.Degree 1 (fun t => ((t+49:ℕ):ℤ)-48) := by
    rw [Conv.Differences.Degree,Conv.Differences.Degree]
    intro t
    simp only [Conv.Differences.step]
    omega
  have hl := ((hd.scale (987^2-13)).add (Conv.Differences.Degree.const (28*987^2) 1)).mul
    (denom_degree 49 2 0 11 (by decide))
  have hr := (hd.scale (987^2)).mul (numer_degree 49 2 0 11 (by decide) (by decide))
  have h : Conv.Differences.Degree 23 (fun t => cap (t+49)) := by
    simpa only [cap,sub_eq_add_neg,neg_one_mul] using hl.add (hr.scale (-1))
  have hh := h.positive (by decide +kernel) (n-49)
  rwa [Nat.sub_add_cancel hn] at hh

theorem large (n k : ℕ) (hk : 32 ≤ k) (hs : k ≤ (2*n-2)/3) :
    scaledGap n 11 < scaledGap n k := by
  have hn : 49 ≤ n := by omega
  have hu := tail n 13 32 k (by decide) (by decide) (by decide) hk hs
  have hv : 0 < (cap n:ℝ) := by exact_mod_cast cap_pos n hn
  rw [cap,Int.cast_sub,Int.cast_mul,Int.cast_mul _ (numer _ _ _ _),
    numerator n 11 (by omega) (by omega),square n 11 (by omega)] at hv
  push_cast at hv
  have h₀ : (49:ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_lt_of_le _ hu
  unfold oddColumnConstant
  rw [show Nat.fib (13+3)=987 by decide]
  norm_num
  have h₁ : 0 < (n:ℝ)-32-17+1 := by linarith
  field_simp
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (wordCount n 11:ℝ))
  linarith only [hv]

end Patterns.FibRow
