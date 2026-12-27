import Patterns.SpaceTerm

/-!
# Exact support at each dimer count

For p at least two, replacing two ordinary steps by a dimer
costs p-2 units. The boundary saves one unit only when an
ordinary step is available.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset

variable {p s n r i a b : ℕ}

theorem core_nn (p s n r i a : ℕ) : 0 ≤ core p s n r i a :=
  mul_nonneg (Nat.cast_nonneg _) (walk_nn _ _ _ _ _)

theorem term_nn (p b s n r i a : ℕ) : 0 ≤ term p b s n r i a := by
  cases r with
  | zero => exact core_nn _ _ _ _ _ _
  | succ r =>
    exact add_nonneg (core_nn _ _ _ _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (core_nn _ _ _ _ _ _))

theorem cost (hp : 2 ≤ p) (hr : 2*i ≤ r) (a s : ℕ) :
    a+i*p+s+(r-2*i) = a+s+r+(p-2)*i := by
  have he : (p-2)*i+2*i = i*p := by rw [← Nat.add_mul,Nat.sub_add_cancel hp,Nat.mul_comm]
  omega

theorem core_below (hp : 2 ≤ p) (h : n < a+s+r+(p-2)*i) :
    core p s n r i a = 0 := by
  rcases lt_or_ge r (2*i) with he|he
  · exact over he _ _ _ _
  rw [core,below (by rwa [cost hp he] : n < a+i*p+s+(r-2*i)),mul_zero]

theorem core_pos (hp : 2 ≤ p) (hr : 2*i ≤ r) (h : a+s+r+(p-2)*i ≤ n) :
    0 < core p s n r i a := by
  rw [core]
  apply mul_pos
  · exact_mod_cast Nat.choose_pos (by omega : i ≤ r-i)
  exact walk_pos (by omega) (by rwa [cost hp hr])

theorem term_below (hp : 2 ≤ p) (hb : b ≤ 1) (h : n < s+r+(p-2)*i) :
    term p b s n r i b = 0 := by
  cases r with
  | zero => exact core_below hp (by omega)
  | succ r =>
    rw [term,core_below hp (by omega : n < b+s+(r+1)+(p-2)*i)]
    rcases (by omega : b = 0 ∨ b = 1) with he|he
    · rw [he,Nat.cast_zero,zero_mul,zero_add]
    rw [core_below hp (by omega : n < b+s+r+(p-2)*i),mul_zero,zero_add]

theorem term_pos (hp : 2 ≤ p) (hb : b ≤ 1) (hr : 2*i < r) (h : s+r+(p-2)*i ≤ n) :
    0 < term p b s n r i b := by
  obtain _|r := r
  · omega
  rw [term]
  rcases (by omega : b = 0 ∨ b = 1) with he|he
  · rw [he,Nat.cast_zero,zero_mul,add_zero]
    exact core_pos hp hr.le (by omega)
  exact add_pos_of_nonneg_of_pos (core_nn _ _ _ _ _ _)
    (mul_pos (by exact_mod_cast (by omega : 0 < b) : 0 < (b:ℝ)) (core_pos hp (by omega) (by omega)))

theorem support (hp : 2 ≤ p) (hb : b ≤ 1) :
    0 < term p b s n r i b ↔ 2*i ≤ r ∧ s+r+(p-2)*i+(if 2*i=r then b else 0) ≤ n := by
  rcases lt_trichotomy (2*i) r with h|h|h
  · rw [if_neg h.ne,Nat.add_zero,and_iff_right h.le]
    exact ⟨fun he => le_of_not_gt fun hl => he.ne (term_below hp hb hl).symm,term_pos hp hb h⟩
  · subst r
    rw [term_diag,if_pos rfl,and_iff_right le_rfl]
    have he := cost hp (le_refl (2*i)) b s
    rw [Nat.sub_self,Nat.add_zero] at he
    constructor
    · intro hi
      by_contra! hn
      rw [shift_zero (by omega : n < b+i*p+s)] at hi
      exact lt_irrefl _ hi
    intro hn
    rw [shifted,if_pos (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : s ≤ n-(b+i*p))
  rw [term_over h]
  simp [not_le.mpr h]

end Patterns.Weighted.Space
