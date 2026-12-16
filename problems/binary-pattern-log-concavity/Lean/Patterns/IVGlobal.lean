import Patterns.IVBridge
import Patterns.IVTail

/-! Exact finite-row minimizers of the unshifted gap for the two
length-three extras beginning with one, at unit weight. -/

noncomputable section
namespace Patterns.Weighted.Down
variable (w : Family)

theorem unit_odd (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n j k : ℕ) (hn : 1 ≤ n) (hj : j%2=1)
    (hj' : j ≤ 9) (hk : j < k) (hv : 0 < w.words n k) :
    w.gap false n j < w.gap false n k := by
  by_cases hk' : k < 20
  · exact short_odd w hb hu hz hp n j k hn hj hk hk' hv
  have hn' := (three_support w hb hu hz hp n k hn).mp hv
  have h₁ : w.gap false n j ≤ w.gap false n 9 := by
    rcases hj'.eq_or_lt with rfl|hl
    · exact le_rfl
    exact (short_odd w hb hu hz hp n j 9 hn hj hl (by decide)
      ((three_support w hb hu hz hp n 9 hn).mpr (by omega))).le
  have h₂ := nine_envelope w hb hu hz hp n (by omega)
  have h₃ := even_tail w hb hu hp n 20 k hn (by decide) (by decide) (by omega) hv
  apply (h₁.trans_lt h₂).trans_le
  convert h₃ using 1
  norm_num
  rw [show (n:ℝ)-20-10=n-30 by ring]

/-- The unique minimizing score of a nonempty finite row, without a
requirement that the second column have positive count. -/
def Winner (n K j : ℕ) : Prop :=
  K ≤ j ∧ 0 < w.words n j ∧
    ∀ k : ℕ, K ≤ k → 0 < w.words n k → k ≠ j → w.gap false n j < w.gap false n k

theorem unit_winner (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) {K N : ℕ} (h : SwitchAt 1 K N)
    (n : ℕ) (hn : 1 ≤ n) (hk : 0 < w.words n K) :
    Winner w n K (if n < N then K else K+1) := by
  have h₀ : SwitchAt (w.a+w.b) K N := by rwa [hp]
  have h₁ : (K+1)%2=1 ∧ K+1 ≤ 9 ∧ 3*(K+1)+2 ≤ 2*N := by
    rcases h with ⟨_,hh⟩ | ⟨hf,_⟩
    · rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    · omega
  split
  · rename_i hlt
    refine ⟨le_rfl,hk,?_⟩
    intro k hkg hv hne
    have hn' := (three_support w hb hu hz hp n k hn).mp hv
    have hv' := (three_support w hb hu hz hp n (K+1) hn).mpr (by omega)
    have hm := (unit_switch w hb hu hz h₀ n hn hk hv').1.mpr hlt
    rcases (show k=K+1 ∨ K+1 < k by omega) with rfl|hl
    · exact hm
    exact hm.trans (unit_odd w hb hu hz hp n (K+1) k hn h₁.1 h₁.2.1 hl hv)
  · rename_i hge
    have hv' := (three_support w hb hu hz hp n (K+1) hn).mpr (by omega)
    refine ⟨by omega,hv',?_⟩
    intro k hkg hv hne
    rcases (show k=K ∨ K+1 < k by omega) with rfl|hl
    · exact (unit_switch w hb hu hz h₀ n hn hk hv').2.mpr (by omega)
    exact unit_odd w hb hu hz hp n (K+1) k hn h₁.1 h₁.2.1 hl hv

end Patterns.Weighted.Down
