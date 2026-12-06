import Patterns.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The row bound is proved by a binomial transform.  No results on roots of
polynomials are required. -/

namespace Patterns
namespace Newton

open Finset

private def StrongLC (f : ℕ → ℚ) : Prop :=
  ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

private theorem strongLC_step {f : ℕ → ℚ} (hf : StrongLC f) :
    StrongLC (fun i => f i + f (i+1)) := by
  intro i j hij
  have hmiddle : f i * f (j+2) ≤ f (i+2) * f j := by
    rcases eq_or_lt_of_le hij with rfl | hij'
    · rw [mul_comm]
    · exact (hf i (j+1) (by omega)).trans (hf (i+1) j (by omega))
  nlinarith only [hmiddle, hf i j hij, hf (i+1) (j+1) (by omega)]

private def transform (f : ℕ → ℚ) (q t : ℕ) : ℚ :=
  ∑ i ∈ range (q+1), (q.choose i : ℚ) * f (t+i)

private theorem transform_succ (f : ℕ → ℚ) (q j : ℕ) :
    transform f (q+1) j = transform f q j + transform f q (j+1) := by
  simpa only [transform, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_comm j 1,
    Nat.add_comm 1] using Finset.sum_choose_succ_mul (fun i _ => f (j+i)) q

private theorem transform_strongLC {f : ℕ → ℚ} (hf : StrongLC f) (q : ℕ) :
    StrongLC (transform f q) := by
  induction q with
  | zero =>
    intro i j hij
    simpa [transform] using hf i j hij
  | succ q h =>
    simpa only [StrongLC, transform_succ] using strongLC_step h

private theorem transform_column {f : ℕ → ℚ} (hf : StrongLC f) (q : ℕ) :
    transform f q 0 * transform f (q+2) 0 ≤ transform f (q+1) 0 ^ 2 := by
  have h := transform_strongLC hf q 0 1 (by decide)
  simp only [transform_succ, Nat.reduceAdd] at *
  nlinarith only [h]

/-- Reversed coefficients of the unshifted row, divided by the corresponding
binomial coefficient.  Here r = 2h+p with p either zero or one. -/
private def base (h p D j : ℕ) : ℚ :=
  if j ≤ h then ((h+p+j).choose (h-j) : ℚ) / D.choose j else 0

private def ratio (h p D j : ℕ) : ℚ :=
  if j < h then
    ((h:ℚ)+p+j+1) / (2*(2*(j:ℚ)+2*p+1)) * (((h:ℚ)-j) / ((D:ℚ)-j))
  else 0

private theorem base_nn (h p D j : ℕ) : 0 ≤ base h p D j := by
  unfold base
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem base_next {h p D j : ℕ} (hp : p ≤ 1) (hD : h ≤ D) :
    base h p D (j+1) = base h p D j * ratio h p D j := by
  by_cases hj : j < h
  · have hden : 0 < (D.choose j : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hden' : 0 < (D.choose (j+1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hjD : (j:ℚ) < D := by exact_mod_cast (show j < D by omega)
    let a := h+p+j
    let b := h-(j+1)
    have hab : b ≤ a := by dsimp [a,b]; omega
    have h1 := Nat.choose_mul_succ_eq a b
    have h2 := Nat.choose_succ_right_eq a b
    have hx : (a+1).choose b * (a+1-b) * (a-b) =
        a.choose (b+1) * (a+1) * (b+1) := by
      rw [← h1]
      calc
        _ = (a.choose b * (a-b)) * (a+1) := by ring
        _ = _ := by rw [← h2]; ring
    have ha : a-b = 2*j+p+1 := by dsimp [a,b]; omega
    have hb : a+1-b = 2*j+p+2 := by dsimp [a,b]; omega
    have hc : b+1 = h-j := by dsimp [b]; omega
    rw [ha,hb,hc] at hx
    have he : (2*j+p+2)*(2*j+p+1) = 2*(j+1)*(2*j+2*p+1) := by
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> ring
    have hx' : ((a+1).choose b : ℚ) * ((2*j+p+2:ℕ):ℚ) * ((2*j+p+1:ℕ):ℚ) =
        (a.choose (h-j):ℚ) * ((a+1:ℕ):ℚ) * ((h-j:ℕ):ℚ) := by exact_mod_cast hx
    have hy : (D.choose (j+1) : ℚ) * ((j:ℚ)+1) =
        (D.choose j : ℚ) * ((D:ℚ)-j) := by
      rw [← Nat.cast_sub (show j ≤ D by omega)]
      exact_mod_cast Nat.choose_succ_right_eq D j
    have hpar : ((2*j+p+2:ℕ):ℚ) * ((2*j+p+1:ℕ):ℚ) =
        2*((j:ℚ)+1)*(2*(j:ℚ)+2*p+1) := by exact_mod_cast he
    have htop : h+p+(j+1) = a+1 := by dsimp [a]; omega
    simp only [base, ratio, if_pos (show j+1 ≤ h by omega), if_pos (le_of_lt hj),
      if_pos hj, htop]
    change ((a+1).choose b : ℚ) / D.choose (j+1) = _
    rw [mul_assoc, hpar] at hx'
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hj)] at hx'
    have haQ : (a:ℚ) = (h:ℚ)+p+j := by simp [a]
    rw [haQ] at hx'
    have hs : 0 < 2 * (2*(j:ℚ)+2*p+1) := by positivity
    field_simp [ne_of_gt hden, ne_of_gt hden', ne_of_gt (sub_pos.mpr hjD),
      ne_of_gt hs]
    linear_combination (norm := (simp only [a]; ring))
      (D.choose (j+1) : ℚ) * hx' -
      ((a+1).choose b : ℚ) * (2*(2*(j:ℚ)+2*p+1)) * hy
  · simp [base, ratio, hj, show ¬ j+1 ≤ h by omega]

-- The two factors of the adjacent-coefficient ratio are decreasing
-- separately. Their product controls all two-by-two coefficient minors.
private theorem ratio_anti {h p D i j : ℕ} (hD : h ≤ D) (hij : i ≤ j) :
    ratio h p D j ≤ ratio h p D i := by
  by_cases hj : j < h
  · have hi : i < h := by omega
    have hj' : (j:ℚ) < h := by exact_mod_cast hj
    have hi' : (i:ℚ) ≤ j := by exact_mod_cast hij
    have hD' : (h:ℚ) ≤ D := by exact_mod_cast hD
    simp only [ratio, if_pos hj, if_pos hi]
    apply mul_le_mul
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_nonneg (show 0 ≤ (2*(h:ℚ)+1) by positivity) (sub_nonneg.mpr hi')]
    · apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD') (sub_nonneg.mpr hi')]
    · apply div_nonneg <;> linarith
    · exact div_nonneg (by positivity) (by positivity)
  · simp only [ratio, if_neg hj]
    split
    · rename_i hi
      have hi' : (i:ℚ) < h := by exact_mod_cast hi
      have hD' : (h:ℚ) ≤ D := by exact_mod_cast hD
      exact mul_nonneg (div_nonneg (by positivity) (by positivity))
        (div_nonneg (by linarith) (by linarith))
    · exact le_rfl

private theorem base_strongLC {h p D : ℕ} (hp : p ≤ 1) (hD : h ≤ D) :
    StrongLC (base h p D) := by
  intro i j hij
  rw [base_next hp hD (j := j), base_next hp hD (j := i)]
  have h' := mul_le_mul_of_nonneg_left (ratio_anti (p := p) hD hij)
    (mul_nonneg (base_nn h p D i) (base_nn h p D j))
  nlinarith only [h']

/-- Translating the unshifted polynomial by one is a binomial transform of
its reversed, binomially normalized coefficients. -/
private theorem row_transform {h p D q : ℕ} (hp : p ≤ 1) (hq : q ≤ D) :
    (M (h+p+D) (2*h+p) (D-q) : ℚ) =
      (D.choose q : ℚ) * transform (base h p D) q 0 := by
  unfold M
  push_cast
  rw [show h+p+D+1 = h+p+(D+1) by omega, sum_range_add]
  have hzero : (∑ m ∈ range (h+p), (T (2*h+p) m : ℚ) *
      ((h+p+D-m).choose (D-q):ℚ)) = 0 := by
    apply sum_eq_zero
    intro m hm
    have hm' := mem_range.mp hm
    simp [T, show m ≤ 2*h+p by omega, Nat.choose_eq_zero_of_lt
      (show m < 2*h+p-m by omega)]
  rw [hzero, zero_add]
  have shrink : range (q+1) ⊆ range (D+1) := range_mono (by omega)
  rw [← sum_subset (f := fun j => (T (2*h+p) (h+p+j):ℚ) *
    ((h+p+D-(h+p+j)).choose (D-q):ℚ)) shrink (fun j hjD hj => by
    have hjD' := mem_range.mp hjD
    simp only [mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (show h+p+D-(h+p+j) < D-q by omega)])]
  simp only [transform, Nat.zero_add, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjq : j ≤ q := by simpa using mem_range.mp hj
  have hjD : j ≤ D := by omega
  have hcoeff := Nat.choose_mul (n := D) (k := q) hjq
  have hsym : (D-j).choose (q-j) = (D-j).choose (D-q) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at hcoeff
  have hcoeff' : (D.choose q : ℚ) * (q.choose j : ℚ) =
      (D.choose j : ℚ) * ((D-j).choose (D-q) : ℚ) := by exact_mod_cast hcoeff
  rw [← mul_assoc, hcoeff']
  rw [show h+p+D-(h+p+j) = D-j by omega]
  by_cases hjh : j ≤ h
  · simp only [T, if_pos (show h+p+j ≤ 2*h+p by omega), base, if_pos hjh,
      show 2*h+p-(h+p+j) = h-j by omega]
    have hd : (D.choose j : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjD
    field_simp
  · simp [T, base, hjh, show ¬h+p+j ≤ 2*h+p by omega]

end Newton

/-- Newton's inequality, with its degree factors, for a complete row of M. -/
theorem M_newton (n r s : ℕ) (hr : r ≤ n) (hs : 1 ≤ s)
    (hsD : s < n-(r+1)/2) :
    M n r (s-1) * M n r (s+1) * (s+1) * (n-(r+1)/2-s+1) ≤
      M n r s ^ 2 * s * (n-(r+1)/2-s) := by
  let h := r/2
  let p := r%2
  let D := n-(r+1)/2
  let q := D-s-1
  have hp : p ≤ 1 := by dsimp [p]; omega
  have hr' : 2*h+p = r := by dsimp [h,p]; omega
  have hn' : h+p+D = n := by dsimp [h,p,D]; omega
  have hD : h ≤ D := by dsimp [h,D]; omega
  have hqs : q+1 = D-s := by dsimp [q,D] at *; omega
  have hq : q+2 ≤ D := by dsimp [q,D] at *; omega
  have hq0 := Newton.row_transform (h := h) hp (show q ≤ D by omega)
  have hq1 := Newton.row_transform (h := h) hp (show q+1 ≤ D by omega)
  have hq2 := Newton.row_transform (h := h) hp hq
  have hqS : D-q = s+1 := by dsimp [q,D] at *; omega
  have hqS' : D-(q+1) = s := by omega
  have hqS'' : D-(q+2) = s-1 := by omega
  rw [hr', hn', hqS] at hq0
  rw [hr', hn', hqS'] at hq1
  rw [hr', hn', hqS''] at hq2
  have hy := Newton.transform_column (Newton.base_strongLC hp hD) q
  have hfac : D.choose (q+2) * D.choose q * (s+1) * (q+2) =
      D.choose (q+1)^2 * s * (q+1) := by
    have h1 := Nat.choose_succ_right_eq D q
    have h2 := Nat.choose_succ_right_eq D (q+1)
    rw [hqS] at h1
    rw [hqS'] at h2
    calc
      _ = (D.choose q * (s+1)) * (D.choose (q+2) * (q+2)) := by ring
      _ = _ := by rw [← h1,h2]; ring
  have hfac' : (D.choose (q+2):ℚ) * D.choose q * ((s:ℚ)+1) * ((q:ℚ)+2) =
      (D.choose (q+1):ℚ)^2 * s * ((q:ℚ)+1) := by exact_mod_cast hfac
  have hscale : 0 ≤ (D.choose (q+1):ℚ)^2 * s * ((q:ℚ)+1) := by positivity
  have hreal : (M n r (s-1):ℚ) * M n r (s+1) * ((s:ℚ)+1) * ((q:ℚ)+2) ≤
      (M n r s:ℚ)^2 * s * ((q:ℚ)+1) := by
    rw [hq2,hq0,hq1]
    calc
      _ = ((D.choose (q+2):ℚ) * D.choose q * ((s:ℚ)+1) * ((q:ℚ)+2)) *
          (Newton.transform (Newton.base h p D) q 0 *
            Newton.transform (Newton.base h p D) (q+2) 0) := by ring
      _ ≤ _ := by
        rw [hfac']
        convert mul_le_mul_of_nonneg_left hy hscale using 1
        ring
  change M n r (s-1)*M n r (s+1)*(s+1)*(D-s+1) ≤ M n r s^2*s*(D-s)
  rw [← hqs]
  exact_mod_cast hreal

end Patterns
