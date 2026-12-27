import DecodeWords
import WordBook
import Bank7

/-! An exponential lower bound for minimum-area hexagons with perfect
matching and prescribed forcing number. The small endpoint uses the
already verified seven-bank. -/
namespace Hex.Honey.Grow

theorem multiplicity (n r : ℕ) (a : 1 ≤ n) (v : r ≤ 3) :
    AtLeast (4*n+3+r) ((9*21^n*(n+r).choose n+1)/2) := by
  by_cases e : 2 ≤ n+r
  · rw [add_comm (4*n) 3]
    exact Series.verified.many n r a e v
  obtain ⟨rfl,rfl⟩ : n=1 ∧ r=0 := by omega
  exact at_least_7.mono (by decide)

theorem billion : H 26=224 ∧ AtLeast 26 1029193452 := by
  refine ⟨(main_result.2.2 26 (by decide)).1,?_⟩
  exact multiplicity 5 3 (by decide) (by decide)

theorem exponential (k : ℕ) (v : 7 ≤ k) : AtLeast k (4*21^((k-3)/4)) := by
  let n := (k-3)/4
  let r := (k-3)%4
  have g : k=4*n+3+r := by unfold n r;omega
  have y := multiplicity n r (by omega) (by omega)
  rw [← g] at y
  have p := Nat.choose_pos (show n ≤ n+r by omega)
  have t := Nat.mul_le_mul_left (9*21^n) p
  apply y.mono
  change 4*21^n ≤ _
  omega

end Hex.Honey.Grow
