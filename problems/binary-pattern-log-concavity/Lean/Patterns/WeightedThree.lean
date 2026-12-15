import Patterns.ShiftedMatrix
import Patterns.WeightedFamily

/-! At unit weight, a three-bit factor in either direction gives one of
four adjacent diagonals of the Fibonacci tiling matrix M. This module
proves the sharp finite inequality and all cutoff infima on literal words. -/

open Patterns.Shifted
noncomputable section
namespace Patterns.Weighted

private theorem plain_fib (m : Model) (hz : m.z = 1) (n r s : ℕ) :
    plain m 1 r n s = (M n r s : ℝ) := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    cases n with
    | zero =>
      rw [plain_init _ _ _ _ le_rfl]
      cases r <;> cases s <;> simp [M, T]
    | succ n =>
      match r with
      | 0 => simp [plain, row, shifted, M_zero]
      | 1 =>
        rw [M_one]
        simp [plain, row, bare, shifted]
      | i+2 =>
        rw [M_succ, Nat.cast_add, ← ih i (by omega), ← ih (i+1) (by omega)]
        unfold plain
        rw [row]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          show (bare m).z = 1 by exact hz, one_mul,
          row_shift (bare m) 1 s (n+1) _ 1, Nat.le_add_left, if_true, Nat.add_one_sub_one]
        rw [add_comm]

private theorem row_fib (m : Model) (hz : m.z = 1) (o n r s : ℕ) (ho : o ≤ 1)
    (hb : m.boundary = o) (hn : 1 ≤ n) :
    row m 1 s (n-o) r 0 = (M n (r+o) s : ℝ) := by
  rw [row_decomp, hb]
  rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
  · simp [plain_fib m hz]
  · obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1, by omega⟩
    cases r with
    | zero => simp [plain_fib m hz, M_one, M_zero]
    | succ r =>
      rw [M_succ]
      simp [plain_fib m hz, add_comm]

namespace Family

variable (w : Family)

/-- Actual tiling length in column k for three-bit extra factors. -/
def index (k : ℕ) : ℕ := k + w.model.rowShift + w.offset

private theorem boundary_offset : w.model.boundary = (w.offset : ℝ) := by
  simp only [model, offset]
  split <;> simp

theorem three_count (hp : w.a+w.b=1) (hz : w.z=1) (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k = (M n (w.index k) (k+w.model.degreeShift) : ℝ) := by
  have ho : w.offset ≤ 1 := by unfold offset; split <;> simp
  rw [words_eq_entry w n k hn, entry, hp, row_shift w.model _ _ n _ w.offset,
    if_pos (ho.trans hn)]
  exact row_fib w.model hz w.offset _ _ _ ho w.boundary_offset hn

private theorem mass_fib (hp : w.a+w.b=1) (hz : w.z=1) (r : ℕ) :
    mass w.model r = (Nat.fib (r+w.offset+1) : ℝ) := by
  have h : w.model.p = 1 := by
    change (w.a : ℝ)+w.b = 1
    exact_mod_cast hp
  have hz' : w.model.z = 1 := hz
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      rw [mass]
      have ho : w.offset = 0 ∨ w.offset = 1 := by unfold offset; split <;> simp
      rcases ho with ho | ho <;> rw [ho] <;> norm_num [Nat.fib]
    | 1 =>
      rw [mass, h, w.boundary_offset]
      have ho : w.offset = 0 ∨ w.offset = 1 := by unfold offset; split <;> simp
      rcases ho with ho | ho <;> rw [ho] <;> norm_num [Nat.fib]
    | i+2 =>
      rw [mass, h, hz', ih (i+1) (by omega), ih i (by omega),
        show i+2+w.offset+1 = i+w.offset+1+2 by omega, Nat.fib_add_two,
        Nat.cast_add, show i+1+w.offset+1=i+w.offset+1+1 by omega]
      ring

theorem three_gamma (hp : w.a+w.b=1) (hz : w.z=1) (k : ℕ) (hk : 1 ≤ k) :
    gamma w.model k =
      1+((k : ℝ)+w.model.degreeShift)*(-1 : ℝ)^(w.index k)/(Nat.fib (w.index k+1) : ℝ)^2 := by
  have h : w.model.p = 1 := by
    change (w.a : ℝ)+w.b = 1
    exact_mod_cast hp
  have hz' : w.model.z = 1 := hz
  have hd : det w.model k = (-1 : ℝ)^(w.index k) := by
    rw [det, h, hz', w.boundary_offset, index]
    have ho : w.offset = 0 ∨ w.offset = 1 := by unfold offset; split <;> simp
    rcases ho with ho | ho
    · rw [ho, Nat.cast_zero, zero_mul, zero_sub, Nat.add_zero,
        ← pow_succ, Nat.sub_add_cancel (by omega)]
    · rw [ho, Nat.cast_one, show (1 : ℝ)*(1+1)-1 = 1 by norm_num, mul_one]
      conv_rhs =>
        rw [show k+w.model.rowShift+1=k+w.model.rowShift-1+2 by omega,
          pow_add, neg_one_sq, mul_one]
  rw [gamma, hd, mass_fib w hp hz]
  rfl

private theorem index_bounds (k : ℕ) :
    w.index k ≤ k+w.model.degreeShift+2 ∧ k+w.model.degreeShift ≤ w.index k+1 := by
  unfold index
  simp only [model, offset]
  cases w.base <;> cases w.start <;> simp <;> omega

private theorem multiplier (useDegree : Bool) (k : ℕ) :
    scale (w.correction useDegree) k * (((k+w.model.degreeShift : ℕ) : ℝ)+1) =
      (if useDegree then (k : ℝ)+w.model.degreeShift else k) + 1 := by
  unfold correction scale
  cases useDegree
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add]
    rw [show (k : ℝ)+w.model.degreeShift+1=(k : ℝ)+1+w.model.degreeShift by ring,
        div_mul_cancel₀ _ (by positivity)]
  · simp [div_self (show (k : ℝ)+1 ≠ 0 by positivity)]

/-- For all four orientations and both scalings the gap strictly exceeds
its own fixed-column limit, even at a supported endpoint. -/
theorem three_column_bound (hp : w.a+w.b=1) (hz : w.z=1) (useDegree : Bool)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  rw [w.three_count hp hz n k hn] at hu
  have hc : 0 < M n (w.index k) (k+w.model.degreeShift) := by exact_mod_cast hu
  have h := w.index_bounds k
  have hmat := matrix_gap n (w.index k) (k+w.model.degreeShift)
    (by unfold index; omega) (by omega) h.1 h.2 hc
  have hs : 0 < scale (w.correction useDegree) k := by
    unfold scale correction
    split <;> positivity
  have hv := mul_lt_mul_of_pos_left hmat hs
  rw [← mul_assoc, multiplier] at hv
  rw [column, w.three_gamma hp hz k hk, gap, w.three_count hp hz n (k-1) hn,
    w.three_count hp hz n (k+1) hn, w.three_count hp hz n k hn,
    show w.index (k-1) = w.index k - 1 by unfold index; omega,
    show w.index (k+1) = w.index k + 1 by unfold index; omega,
    show k-1+w.model.degreeShift = k+w.model.degreeShift-1 by omega,
    show k+1+w.model.degreeShift = k+w.model.degreeShift+1 by omega]
  simpa only [Nat.cast_add] using hv

theorem three_cutoff_bound (hp : w.a+w.b=1) (hz : w.z=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hu : 0 < w.words n k) :
    w.best useDegree K < w.gap useDegree n k := by
  have h := w.best_isLeast useDegree K hK
  exact lt_of_le_of_lt (h.2 ⟨k, hk, rfl⟩)
    (w.three_column_bound hp hz useDegree n k hn (by omega) hu)

theorem three_uniform_iff (hp : w.a+w.b=1) (hz : w.z=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < w.words n k → x < w.gap useDegree n k)
      ↔ x ≤ w.best useDegree K := by
  constructor
  · intro hb
    by_contra! hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact (hb n k hn (by omega) hu).asymm hs
  · intro hx n k hn hk hu
    exact hx.trans_lt (w.three_cutoff_bound hp hz useDegree K hK n k hn hk hu)

/-- The exact infimum, starting from literal counts of words ending in one. -/
theorem three_sInf (hp : w.a+w.b=1) (hz : w.z=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,_,hk,hu,_⟩ := w.larger_fails useDegree K hK (w.best useDegree K+1)
      (by linarith) 0
    exact ⟨_, n, k, hn, by omega, hu, rfl⟩
  · rintro x ⟨n,k,hn,hk,hu,rfl⟩
    exact (w.three_cutoff_bound hp hz useDegree K hK n k hn hk hu).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact ⟨_, ⟨n,k,hn, by omega, hu, rfl⟩, hs⟩

end Family
end Patterns.Weighted
