import Patterns.IVUnit
import Patterns.WeightedThree

/-! The five changes of column, stated for literal binary words. -/

noncomputable section
namespace Patterns.Weighted.Down

/-- Length minus two, cutoff, first length at which the next score wins. -/
def SwitchAt (p K N : ℕ) : Prop :=
  (p=1 ∧ ((K=2 ∧ N=9) ∨ (K=4 ∧ N=18) ∨ (K=6 ∧ N=62) ∨ (K=8 ∧ N=2308))) ∨
  (p=2 ∧ K=2 ∧ N=68)

variable (w : Family)

theorem three_support (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) :
    0 < w.words n k ↔ 3*k+2 ≤ 2*n := by
  have hi : w.index k=k := by simp [Family.index,Family.model,Family.offset,hb,hu]
  have hs : w.model.degreeShift=1 := by simp [Family.model,hb,hu]
  rw [w.three_count hp hz n k hn,hi,hs,Nat.cast_pos,Shifted.M_pos]
  omega

private theorem short_four {n : ℕ} (hn : 1 ≤ n) (h : 0 < coeff 2 n 3) : 7 ≤ n := by
  by_contra! he
  have : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide +kernel

/-- Below the indicated length K wins, and from it on K+1 wins strictly.
This only needs the two entries being compared to have positive counts. -/
theorem unit_switch (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    {K N : ℕ} (h : SwitchAt (w.a+w.b) K N) (n : ℕ) (hn : 1 ≤ n)
    (hk : 0 < w.words n K) (hk' : 0 < w.words n (K+1)) :
    (w.gap false n K < w.gap false n (K+1) ↔ n < N) ∧
    (w.gap false n (K+1) < w.gap false n K ↔ N ≤ n) := by
  rw [(gap_sign w hb hu hz n K hn hk hk').1,(gap_sign w hb hu hz n K hn hk hk').2]
  rcases h with ⟨hp,h⟩ | ⟨hp,rfl,rfl⟩
  · have hn' := (three_support w hb hu hz hp _ _ hn).mp hk'
    rw [hp]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact three_at_2 n (by omega)
    · exact three_at_4 n (by omega)
    · exact three_at_6 n (by omega)
    · exact three_at_8 n (by omega)
  · rw [words_eq w hb hu hz n 3 hn,hp,Nat.cast_pos] at hk'
    rw [hp]
    exact four_at_2 n (short_four hn hk')

end Patterns.Weighted.Down
