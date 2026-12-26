import Patterns.LastShiftForm

/-!
# A constant column at the reference has a shorter strict failure

In orientation IV with odd score k, test length (k+1)p-1 for p ≥ 2.
The two lower rows agree with the continuation. Its right row is
one less than the literal count. For p = 1 an earlier length already
contradicts the cross-multiplied identity, without dividing by a count.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LongPattern LocalAxis Turning

variable {c : Center} {z y : ℝ} {n P K : ℕ}

theorem small_pattern (hz : 0 ≤ z) (hb : c.base = true) (hs : c.start = true)
    (hp : c.p = 1) (hk : 2 ≤ c.k) (hy : y < (c.k:ℝ)+1) :
    level c z y ≠ 0 := by
  intro h
  let n := c.k-1
  have hn : 1 ≤ n := by unfold n; omega
  have hd : degreeShift c = 1 := by simp [degreeShift,hb,hs]
  have h₀ : extended c z n (c.k-1) = 0 := by
    rw [exact_iv hz hn hb hs (by rw [hp,mul_one]),before_degree hz hn (by rw [hd]; omega)]
  have h₁ : extended c z n c.k = (-1)^(c.k+1) := by
    rw [last_iv hz hn hb hs (by rw [hp,mul_one]; omega),
      before_degree hz hn (by rw [hd]; omega),zero_add]
  have hh := identity h n
  rw [h₀,h₁,mul_zero,zero_mul] at hh
  exact (mul_ne_zero (sub_pos.mpr hy).ne' (by norm_num)) hh

def testLength (c : Center) := (c.k+1)*c.p-1

theorem test_size (hp : 2 ≤ c.p) :
    2*c.k+1 ≤ testLength c ∧ (c.k+1)*c.p = testLength c+1 ∧ c.k*c.p ≤ testLength c := by
  have hh := Nat.mul_le_mul_left c.k hp
  unfold testLength
  have he : (c.k+1)*c.p = c.k*c.p + c.p := Nat.succ_mul _ _
  omega

theorem test_support (hz : 0 ≤ z) (hb : c.base = true) (hp : 2 ≤ c.p)
    {i : ℕ} (hi : i ≤ c.k) : 0 < counts c z (testLength c) i := by
  have hn := (test_size hp).1
  let d := resize c (testLength c) (by omega)
  apply (d.support_fixed hz hp i).mpr
  change 2*i+(if c.base then 1 else 0) ≤ testLength c
  rw [hb]
  simp only [if_true]
  omega

theorem test_loss (hz : 0 ≤ z) (hb : c.base = true) (hs : c.start = true)
    (hp : 2 ≤ c.p) (ho : c.k%2 = 1) (h : level c z y = 0) :
    y - trial c z (testLength c) =
      ((c.k:ℝ)+1) * counts c z (testLength c) (c.k-1) / counts c z (testLength c) c.k ^ 2 := by
  obtain ⟨hn,ha,he⟩ := test_size hp
  have hn' : 1 ≤ testLength c := by omega
  have hv := test_support hz hb hp le_rfl
  have hl := le_trans (Nat.mul_le_mul_right c.p (Nat.sub_le c.k 1)) he
  have hh := identity h (testLength c)
  have ht : Odd (c.k+1+1) := Nat.odd_iff.mpr (by omega)
  rw [last_iv hz hn' hb hs ha,ht.neg_one_pow,exact_iv hz hn' hb hs he,
    exact_iv hz hn' hb hs hl] at hh
  rw [trial]
  field_simp
  linear_combination -hh

theorem test_strict (hz : 0 ≤ z) (hb : c.base = true) (hs : c.start = true)
    (hp : 2 ≤ c.p) (ho : c.k%2 = 1) (h : level c z y = 0) :
    trial c z (testLength c) < y := by
  apply sub_pos.mp
  rw [test_loss hz hb hs hp ho h]
  exact div_pos (mul_pos (by positivity) (test_support hz hb hp (Nat.sub_le c.k 1)))
    (sq_pos_of_pos (test_support hz hb hp le_rfl))

theorem pair_pattern (hz : 0 ≤ z) (hb : c.base = true) (hs : c.start = true)
    (hp : c.p = 2) (ho : c.k%2 = 1) (hy : y < (c.k:ℝ)+1) :
    level c z y ≠ 0 := by
  intro h
  have hl := test_strict hz hb hs hp.ge ho h
  have hn : testLength c = 2*c.k+1 := by
    unfold testLength
    rw [hp]
    omega
  let d := resize c (testLength c) (by omega)
  have he : counts c z (testLength c) (c.k+1) = 0 := by
    apply le_antisymm _ (d.row_nonneg _ hz)
    by_contra! hi
    have hu := (d.support_fixed hz hp.ge (c.k+1)).mp hi
    change 2*(c.k+1)+(if c.base then 1 else 0) ≤ testLength c at hu
    omega
  rw [trial,he,mul_zero,zero_div,sub_zero,mul_one] at hl
  exact hl.not_ge hy.le

theorem flat_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (h : Flat P K c z) :
    3 ≤ c.p ∧ 1 ≤ testLength c ∧ 0 < counts c z (testLength c) c.k ∧
      trial c z (testLength c) < reference P K z := by
  obtain ⟨ht,hc',he,_⟩ := h.forces hp hk hc hz
  have hl : P < firstOddAtLeast K :=
    lt_of_not_ge fun h' => (coeff_pos_of_le hp (firstOddAtLeast_pos K hk) h' hz).ne' he
  have hh := (identity_iff (c:=c) (y:=reference P K z) (zero_lt_one.trans ht)).mpr h
  have h₂ : 2 ≤ c.p := by
    by_contra! hn
    have hp' : P ≤ c.p := hc.1
    have hk' := hc'.score
    exact small_pattern hz hc'.base hc'.start (by omega) (by omega)
      (reference_lt P K c.k z) hh
  have h₃ : 3 ≤ c.p := by
    by_contra! hl'
    exact pair_pattern hz hc'.base hc'.start (by omega) hc'.odd (reference_lt P K c.k z) hh
  exact ⟨h₃,by have := (test_size h₂).1; omega,test_support hz hc'.base h₂ le_rfl,
    test_strict hz hc'.base hc'.start h₂ hc'.odd hh⟩

theorem no_flat (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hv : ColumnPass P K c z) : ¬Flat P K c z := by
  intro h
  obtain ⟨_,hn,hi,he⟩ := flat_failure hp hk hc hz h
  exact he.not_ge (hv _ hn hi)

end Patterns.Weighted.LastShift
