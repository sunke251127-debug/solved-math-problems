import Patterns

/-! Five-letter and longer extra patterns. The exponent tests include
columns with a gap and a tail beyond the support threshold. -/

open Patterns Patterns.Weighted Patterns.Weighted.Family Filter Topology

noncomputable section

private def five : Family := ⟨false,false,1,2,by decide,1,by norm_num,le_rfl⟩

example : five.capacity 3=7 := by decide

example : Tendsto (fun n => five.rescaled 1 n 3/five.rescaled 1 n 1) atTop (𝓝 (11/4)) := by
  have ht := five.critical_ratio 1 3
  norm_num [headMass,mass,five,model,Nat.factorial] at ht
  exact ht

example (M : ℕ) :
    IsLUB {x : ℝ | ∃ m, 1 ≤ m ∧ M ≤ m ∧ 0 < five.words m 1 ∧
      x=five.rescaled 1 m 3/five.rescaled 1 m 1} (11/4) := by
  have ht := five.critical_sup (by decide) (by decide : 1 < 3) M
  norm_num [headMass,mass,five,model,Nat.factorial] at ht
  exact ht

example (a : ℝ) :
    (∀ m n, 1 ≤ m → 100 ≤ m → m < n →
      five.rescaled a n 2*five.rescaled a m 5 ≤ five.rescaled a m 2*five.rescaled a n 5) ↔
      a ≤ 1 := five.exponent_iff (by decide) (by decide) _ _

example (w : Family) (hp : 3 ≤ w.a+w.b) :
    w.rescaled (1/2) 12 0*w.rescaled (1/2) 1 5 <
      w.rescaled (1/2) 1 0*w.rescaled (1/2) 12 5 := by
  apply (w.rescaled_tp hp (by norm_num) _ _ _ _ le_rfl (by decide) (by decide)).2.mpr
  constructor <;> apply (LongRow.words_support w (by omega) _ _ (by decide)).2.mpr <;>
    split <;> decide

example (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (b s : Bool) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let w : Family := ⟨b,s,3,0,by decide,z,hz,hu⟩
    0 < w.words n (k+1) → w.reserve n (k+1)+2/15 < w.reserve n k := by
  intro w hy
  have ht : 3 ≤ w.a+w.b := le_rfl
  exact lt_of_le_of_lt (add_le_add_right (Dimer.loss_lower w.model _ ht) _)
    (w.reserve_drop ht n k hn hk hy)

example (w : Family) (hp : 3 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k*w.words (n+2) k ≤ w.words (n+1) k^2 := by
  rw [sq]
  exact w.length_kernel hp n (n+1) k 1 hn (by omega)

example (w : Family) (hp : 3 ≤ w.a+w.b) (m : ℕ) (hm : 11 ≤ m) :
    ∀ᶠ n in atTop, m < n ∧ w.rescaled (5/4) m 2*w.rescaled (5/4) n 5 <
      w.rescaled (5/4) n 2*w.rescaled (5/4) m 5 := by
  apply w.reversed_tail hp (by omega) (by decide) _ (by norm_num)
  exact (LongRow.words_support w (by omega) _ _ (by omega)).2.mpr (by split <;> omega)

private def eight (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : Family :=
  ⟨true,false,3,3,by decide,z,hz,hu⟩

example : (eight 1 (by norm_num) le_rfl).third 6 = -413/10725 := by
  rw [third_eq (eight 1 (by norm_num) le_rfl) rfl rfl (p:=6) rfl (by decide)]
  norm_num [onsetFactor,eight]

example : (eight (28/87) (by norm_num) (by norm_num)).third 6 = 0 := by
  rw [third_eq (eight (28/87) (by norm_num) (by norm_num)) rfl rfl (p:=6) rfl (by decide)]
  norm_num [onsetFactor,eight]

example (w : Family) (hs : w.base=true) (ht : w.start=false) (hp : 7 ≤ w.a+w.b) :
    w.third (w.a+w.b) < 0 :=
  (w.third_negative hs ht rfl (by omega)).mpr (.inl hp)
