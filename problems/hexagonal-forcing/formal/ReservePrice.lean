import RootPrices
import QuietSets

/-! Corner estimates for a branch with one unit of excess cost.
There are x chosen even inputs, and y of the odd inputs are chosen.
The outgoing port is excluded from both counts. -/
namespace Hex.Honey.Branch
open World

def output (b : Bool) (h j : ℕ) := if b then Y h j else Z h j

def reserveCost (f : ℕ → ℕ) (b : Bool) (j z x y : ℕ) : Prop :=
  let w := output b (x+y) j
  let v := baseWeight z y x
  2*w.off < f (x+z+1)*v ∧ 2*w.sum < f (x+z)*v

theorem price_six (b : Bool) {x y z : ℕ} (c : z=1+b.toNat)
    (v : x+z+1≤6) (u : y≤z) : reserveCost floorSix b 1 z x y := by
  have h : ∀ (d : Bool) (l : Fin 5) (m : Fin 3),
      l.val+(1+d.toNat)+1≤6 → m.val≤1+d.toNat →
        let w := output d (l.val+m.val) 1
        let s := baseWeight (1+d.toNat) m.val l.val
        2*w.off < floorSix (l.val+(1+d.toNat)+1)*s ∧
        2*w.sum < floorSix (l.val+(1+d.toNat))*s := by decide +kernel
  have g : b.toNat ≤ 1 := by cases b <;> decide
  subst z
  exact h b ⟨x,by omega⟩ ⟨y,by omega⟩ v u

theorem price_four {y : ℕ} (u : y≤3) :
    reserveCost (fun _ => 6) false 2 3 0 y := by
  unfold reserveCost
  rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

end Hex.Honey.Branch
