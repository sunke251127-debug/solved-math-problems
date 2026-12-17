import Patterns.ParityStrict

/-! Strictness at every finite supported center. The argument uses
only finite positive initial supports and strict relative curvature. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

variable {m n k : ℕ} {a b f g : Coeffs} {r : ℝ}

private theorem before (f g a b : Coeffs) (t : ℝ) {i : ℕ} (h : k < i) :
    Relative.mix f g (bump a i t) b k = Relative.mix f g a b k := by
  unfold Relative.mix convolve
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  simp [bump,show j ≠ i by omega]

private theorem high_gain (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (ha : Strong m a) (hb : Strong n b) (hu : GlobalBound f g k r)
    (hl : 0 < Relative.mix f g a b k) (hm : k+1 ≤ m) :
    Relative.mix f g a b k*Relative.mix f g a b (k+2) < r*Relative.mix f g a b (k+1)^2 := by
  obtain ⟨t,ht,hA⟩ := ha.change (i := k+2) (by omega)
  have he := hu _ _ hA hb.logRow
  rw [before _ _ _ _ _ (by omega : k < k+2),before _ _ _ _ _ (by omega : k+1 < k+2),
    mix_bump _ _ _ _ _ le_rfl,Nat.sub_self] at he
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (lt_add_of_pos_right _
    (mul_pos (mul_pos ht (hf _)) (mul_pos (hg 0) (hb.pos _ (by omega))))) hl) he

private theorem low_gain (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (ha : Strong m a) (hb : Strong n b) (hu : GlobalBound f g k r)
    (hh : 0 < Relative.mix f g a b (k+2)) (hm : m ≤ k) :
    Relative.mix f g a b k*Relative.mix f g a b (k+2) < r*Relative.mix f g a b (k+1)^2 := by
  rw [mix_comm] at hh ⊢
  have hp (i : ℕ) := mul_nonneg (hf i).le (ha.toBase.nn i)
  have hq (i : ℕ) := mul_nonneg (hg i).le (hb.toBase.nn i)
  obtain ⟨i,j,hij,hi,hj⟩ := (convolve_pos_iff hq hp).mp hh
  have h₁ : i ≤ n := le_of_not_gt fun h => (by simp [hb.off i h] at hi)
  have h₂ : j ≤ m := le_of_not_gt fun h => (by simp [ha.off j h] at hj)
  obtain ⟨t,ht,hB⟩ := hb.change (by omega : k-m ≤ n+1)
  have he := hu _ _ ha.logRow hB
  rw [mix_comm,mix_bump _ _ _ _ _ (by omega : k-m ≤ k),
    mix_bump _ _ _ _ _ (by omega : k-m ≤ k+2),
    mix_bump _ _ _ _ _ (by omega : k-m ≤ k+1),show k-(k-m)=m by omega,
    show k+1-(k-m)=m+1 by omega,show k+2-(k-m)=m+2 by omega] at he
  simp only [Pi.mul_apply,ha.off _ (by omega : m < m+1),ha.off _ (by omega : m < m+2),
    mul_zero,add_zero] at he
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_of_pos_right _
    (mul_pos (mul_pos ht (hg _)) (mul_pos (hf m) (ha.pos _ le_rfl)))) hh) he

theorem strict_bound (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (ha : Strong m a) (hb : Strong n b) (hu : GlobalBound f g k r) (hr : 0 < r)
    (hc : 0 < Relative.mix f g a b (k+1)) :
    Relative.mix f g a b k*Relative.mix f g a b (k+2) < r*Relative.mix f g a b (k+1)^2 := by
  by_cases he : 0 < Relative.mix f g a b k*Relative.mix f g a b (k+2)
  · have hn (i : ℕ) : 0 ≤ Relative.mix f g a b i :=
      convolve_nn (fun j => mul_nonneg (hf j).le (ha.toBase.nn j))
        (fun j => mul_nonneg (hg j).le (hb.toBase.nn j)) i
    rcases le_or_gt (k+1) m with h|h
    · exact high_gain hf hg ha hb hu (pos_of_mul_pos_left he (hn _)) h
    · exact low_gain hf hg ha hb hu (pos_of_mul_pos_right he (hn _)) (by omega)
  · exact lt_of_le_of_lt (le_of_not_gt he) (mul_pos hr (pow_pos hc _))

theorem word_strict {u v : Bool} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 0 < r)
    (ht : Test (mass u) (mass v) k r) (hc : 0 < twoWords u v n m (k+1)) :
    twoWords u v n m k*twoWords u v n m (k+2) < r*twoWords u v n m (k+1)^2 := by
  rw [← word_product] at hc ⊢
  exact strict_bound (mass_pos _) (mass_pos _) (strong_falling _ hn) (strong_falling _ hm)
    ((global_iff_test (mass_ref _) (mass_ref _) hr.le).mpr ht) hr hc

end Patterns.Parity
