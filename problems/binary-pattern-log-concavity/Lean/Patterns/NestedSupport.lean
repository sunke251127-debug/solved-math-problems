import Patterns.NestedStep

/-! Sharp support of the distributions of nested unit-step chains.
The free length is n when the word has n+1 bits. -/

noncomputable section
namespace Patterns.Nested
open Chain Weighted

variable (u : Bool) (l : ℕ) (z : ℝ)

private def reqA (n k : ℕ) : Prop :=
  (l+2)*k + (if u then 0 else 1) ≤ (l+1)*n

private def reqB (n k : ℕ) : Prop :=
  (u = false ∨ 1 ≤ k) ∧ (l+2)*k ≤ (l+1)*n + (if u then 1 else 0)

private theorem reqA_inc (n k : ℕ) (h : reqA u l n k) : reqA u l (n+1) k := by
  unfold reqA at *
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

private theorem reqA_start (n k : ℕ) (hk : k ≤ l) (he : k=n) (hu : u=false) :
    reqA u l (n+1) k := by
  subst u
  subst n
  simp only [reqA, Bool.false_eq_true, if_false]
  nlinarith

private theorem reqA_add (n k i : ℕ) (hi : i < l) (hn : i < n) (hk : i < k)
    (h : reqA u l (n-(i+1)) (k-(i+1))) : reqA u l (n+1) k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
  simp only [Nat.add_sub_cancel_left, reqA] at h ⊢
  nlinarith

private theorem req_tail (n k : ℕ) (hn : l ≤ n) (hk : l ≤ k) :
    reqB u l (n-l) (k-l) ↔ (u=false ∨ l < k) ∧ reqA u l (n+1) k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases u <;> simp [reqB, reqA, Nat.mul_add, Nat.add_mul] <;>
    omega

private theorem reqB_inc (n k : ℕ) :
    reqB u l (n+1) (k+1) ↔ reqA u l n k := by
  cases u <;> simp [reqB, reqA, Nat.mul_add] <;> omega

private theorem add_pos_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a+b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro hp
    by_cases h : 0 < a
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h|h) <;> linarith

private def Valid (n : ℕ) : Prop := ∀ k,
    (0 < staircase.A u l z n k ↔ reqA u l n k) ∧
    (0 < staircase.B u l z n k ↔ reqB u l n k)

private theorem validA (hz : 0 < z) (n k : ℕ) (ih : ∀ m ≤ n, Valid u l z m) :
    0 < staircase.A u l z (n+1) k ↔ reqA u l (n+1) k := by
  have ha : 0 ≤ staircase.A u l z n k := staircase.side_nonneg _ _ _ _ _ _ hz.le
  have hj := jump_nonneg u l z hz.le n k
  have hs : 0 ≤ ∑ i ∈ Finset.range l, jump u l z n k i :=
    Finset.sum_nonneg fun i _ => hj i
  have ht := tailB_nonneg u l z hz.le n k l
  rw [staircase_step, add_pos_iff _ _ (add_nonneg ha hs) ht, add_pos_iff _ _ ha hs,
    (ih n le_rfl k).1]
  constructor
  · rintro ((h|h)|h)
    · exact reqA_inc u l n k h
    · by_contra he
      have h₀ : ∑ i ∈ Finset.range l, jump u l z n k i ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        have hi' := Finset.mem_range.mp hi
        unfold jump
        split
        next hh => exact (he (reqA_start u l n k (by omega) (by omega) hh.2.2)).elim
        next =>
          split
          next hh =>
            have hw := (ih (n-(i+1)) (by omega) (k-(i+1))).1
            exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hz.le _)
              (not_lt.mp fun hc => he (reqA_add u l n k i hi' hh.1 hh.2 (hw.mp hc)))
          next => exact le_rfl
      exact h₀.not_gt h
    · unfold tailB at h
      split at h
      next hh =>
        have hb := (ih (n-l) (by omega) (k-l)).2.mp ((mul_pos_iff_of_pos_left
          (pow_pos hz l)).mp h)
        exact ((req_tail u l n k hh.1 hh.2).mp hb).2
      next => exact h.false.elim
  · intro hr
    have hk : k ≤ n := by
      by_contra! h
      have hx := Nat.mul_le_mul_left (l+2) (show n+1 ≤ k from h)
      unfold reqA at hr
      exact (Nat.mul_lt_mul_of_pos_right (show l+1 < l+2 by omega) (by omega : 0 < n+1)).not_ge
        (hx.trans ((Nat.le_add_right _ _).trans hr))
    by_cases ht' : l ≤ k ∧ (u=false ∨ l < k)
    · right
      have hl : l ≤ n := by omega
      rw [tailB, if_pos ⟨hl,ht'.1⟩]
      exact mul_pos (pow_pos hz _) ((ih _ (by omega) _).2.mpr
        ((req_tail u l n k hl ht'.1).mpr ⟨ht'.2,hr⟩))
    left
    by_cases hr' : reqA u l n k
    · exact Or.inl hr'
    right
    apply Finset.sum_pos' (fun i _ => hj i)
    by_cases hb : n=k ∧ u=false
    · have hkl : k < l := Nat.lt_of_not_ge fun h => ht' ⟨h,Or.inl hb.2⟩
      refine ⟨k, Finset.mem_range.mpr hkl, ?_⟩
      rw [jump, if_pos ⟨hb.1.symm, rfl, hb.2⟩]
      exact pow_pos hz _
    · have hk' : 0 < k := by
        by_contra! h
        have hzero : k=0 := by omega
        subst k
        cases u
        · have hn : 0 < n := Nat.pos_of_ne_zero fun h => hb ⟨h,rfl⟩
          exact hr' (by simp [reqA]; exact Nat.mul_pos (by omega) hn)
        · exact hr' (by simp [reqA])
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      rw [jump, if_neg (by omega), if_pos (by omega), Nat.sub_self]
      apply mul_pos (pow_pos hz _)
      apply (ih _ (by omega) 0).1.mpr
      cases u
      · have hne : n ≠ j+1 := fun h => hb ⟨h,rfl⟩
        have hn : 0 < n-(j+1) := by omega
        simp [reqA]
        exact Nat.mul_pos (by omega) hn
      · simp [reqA]

private theorem valid (hz : 0 < z) (n : ℕ) : Valid u l z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
      cases u <;> cases k <;>
        simp [A_init, B_init, reqA, reqB, Nat.mul_add]
      omega
    | succ n =>
      refine ⟨validA u l z hz n k (fun m hm => ih _ (by omega)), ?_⟩
      cases k with
      | zero => cases u <;> simp [B_zero, reqB]
      | succ k =>
        have ha : 0 ≤ staircase.A u l z n k := staircase.side_nonneg _ _ _ _ _ _ hz.le
        have hb : 0 ≤ staircase.B u l z n (k+1) := staircase.side_nonneg _ _ _ _ _ _ hz.le
        rw [B_succ, add_pos_iff _ _ ha hb, (ih n (by omega) k).1,
          (ih n (by omega) (k+1)).2, reqB_inc]
        exact or_iff_left_of_imp (by
          cases u <;> simp [reqB, reqA, Nat.mul_add] <;> omega)

/-- The term subtracted from q n in the maximum score formula. -/
def offset (base u : Bool) (l : ℕ) : ℕ :=
  if base then l+1 else if u then l else 0

/-- All scores from zero through floor((q*n-offset)/(q+1)) occur
with positive weight. Here q=l+1 counts the base pattern as well. -/
theorem Chain.count_pos_iff (p : Chain) (base u : Bool) (l : ℕ)
    (hw : ∀ i < l, p.width i = i+1) (z : ℝ) (hz : 0 < z) (n k : ℕ) (hn : 1 ≤ n) :
    0 < p.count base u l z n k ↔ (l+2)*k + offset base u l ≤ (l+1)*n := by
  rw [p.count_congr staircase base u l (fun i hi => hw i hi)]
  obtain ⟨n, rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  have ha (j : ℕ) : 0 ≤ staircase.A u l z n j := staircase.side_nonneg _ _ _ _ _ _ hz.le
  have hb (j : ℕ) : 0 ≤ staircase.B u l z n j := staircase.side_nonneg _ _ _ _ _ _ hz.le
  have va (j : ℕ) := (valid u l z hz n j).1
  have vb (j : ℕ) := (valid u l z hz n j).2
  by_cases he : base = !u
  · subst base
    rw [count_opposite, add_pos_iff _ _ (ha _) (hb _), va, vb]
    cases u <;> cases k <;> simp [reqA, reqB, offset, Nat.mul_add] <;> omega
  · cases u <;> cases base
    · cases k with
      | zero => simp [count_up, B_zero, offset]
      | succ k =>
        rw [count_up, if_neg (by omega), Nat.add_one_sub_one,
          add_pos_iff _ _ (ha _) (hb _), va, vb]
        simp [reqA, reqB, offset, Nat.mul_add]
        omega
    · exact (he rfl).elim
    · exact (he rfl).elim
    · rw [count_down, add_pos_iff _ _ (ha _) (hb _), va, vb]
      simp [reqA, reqB, offset, Nat.mul_add]
      omega

end Patterns.Nested
