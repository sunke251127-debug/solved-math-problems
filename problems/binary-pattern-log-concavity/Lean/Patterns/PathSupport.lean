import Patterns.PathWords
import Patterns.PathOddWeights

/-! The lower edge in length for each score, including zero hit weight. -/

noncomputable section
namespace Patterns.EdgePath.Law
open Finset

variable (w : EdgePath.Law)

def leftEnd (r : ℕ) : ℕ :=
  if 0 < w.z then (r+1)/2 else if 0 < w.c ∧ 2 ≤ r then r-1 else r

private theorem left_pos (r : ℕ) : 0 < w.tile r (w.leftEnd r) := by
  unfold leftEnd
  by_cases h : 0 < w.z
  · rw [if_pos h]
    have hc : 0 < w.c := h.trans_le w.hzc
    by_cases hr : r ≤ 1
    · rw [show (r+1)/2=r by omega,tile_last]
      norm_num
    by_cases he : r%2=0
    · obtain ⟨a,rfl⟩ : ∃ a, r=2*a+2 := ⟨r/2-1,by omega⟩
      rw [show (2*a+2+1)/2=a+1 by omega,tile_min_even]
      positivity
    · obtain ⟨a,rfl⟩ : ∃ a, r=2*a+3 := ⟨r/2-1,by omega⟩
      rw [show (2*a+3+1)/2=a+2 by omega,first_odd]
      positivity
  · rw [if_neg h]
    split
    · next ht =>
        obtain ⟨a,rfl⟩ : ∃ a, r=a+2 := ⟨r-2,by omega⟩
        rw [show a+2-1=a+1 by omega, tile]
        exact add_pos_of_nonneg_of_pos (w.plain_nn _ _) (mul_pos ht.1 (by simp [plain,T]))
    · simp

private theorem before_left (r i : ℕ) (hi : i < w.leftEnd r) : w.tile r i = 0 := by
  unfold leftEnd at hi
  by_cases hz : 0 < w.z
  · rw [if_pos hz] at hi
    exact w.tile_zero _ _ (by omega)
  rw [if_neg hz] at hi
  have hz' := le_antisymm (not_lt.mp hz) w.hz
  have zero (a b : ℕ) (h : b < a) : w.plain a b = 0 := by
    simp [plain,hz',zero_pow (show a-b ≠ 0 by omega)]
  match r,i with
  | 0,_ => simp at hi
  | 1,j =>
    have : j=0 := by simpa using hi
    rw [this,tile_start]
  | _+2,0 => rw [tile]
  | a+2,b+1 =>
    rw [tile,zero _ _ (by split at hi <;> omega),zero_add]
    by_cases hc : 0 < w.c
    · rw [if_pos ⟨hc,by omega⟩] at hi
      rw [zero _ _ (by omega), mul_zero]
    · rw [le_antisymm (not_lt.mp hc) w.c_nn, zero_mul]

theorem entry_positive_iff (n r s : ℕ) (hs : 1 ≤ s) :
    0 < w.entry n r s ↔ w.leftEnd r + s ≤ n := by
  constructor
  · intro hp
    by_contra! h
    have : w.entry n r s = 0 := by
      unfold entry value
      apply sum_eq_zero
      intro i _
      by_cases hi : i < w.leftEnd r
      · rw [w.before_left _ _ hi, zero_mul]
      · simp [test,Nat.choose_eq_zero_of_lt (show n-i<s by omega)]
    exact hp.ne' this
  · intro h
    have hr : w.leftEnd r ≤ r := by unfold leftEnd; split_ifs <;> omega
    unfold entry value
    apply sum_pos' (fun i _ => mul_nonneg (w.tile_nn _ _) (test_nn _ _ _))
    refine ⟨w.leftEnd r,mem_range.mpr (by omega),mul_pos (w.left_pos r) ?_⟩
    unfold test
    exact_mod_cast Nat.choose_pos (by omega : s ≤ n-w.leftEnd r)

end Patterns.EdgePath.Law

namespace Patterns.Weighted.Family

variable (w : Family)

theorem weighted_three_support (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < w.words n k ↔ k + w.model.degreeShift +
      (if 0 < w.z then (w.index k+1)/2 else k+w.model.rowShift) ≤ n := by
  rw [w.weighted_path_count hp n k hn (Or.inl (by omega)),
    EdgePath.Law.entry_positive_iff _ _ _ _ (by omega),EdgePath.Law.leftEnd]
  by_cases hz : 0 < w.z
  · simp only [show w.pathLaw.z=w.z by rfl,hz,if_true]
    omega
  · by_cases ho : w.offset=0
    · simp only [pathLaw,hz,ho,if_true,if_false,false_and,index]
      omega
    · have ha : w.offset ≤ 1 := by unfold offset; split <;> omega
      have h : w.offset=1 := by omega
      have hi : 2 ≤ w.index k := by unfold index; omega
      simp [pathLaw,hz,ho,hi]
      unfold index
      omega

end Patterns.Weighted.Family
