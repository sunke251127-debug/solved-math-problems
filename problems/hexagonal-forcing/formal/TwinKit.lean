import TwinPlates
import StripWords

/-! Geometry of the initial and repeat alphabets. -/
namespace Hex.Honey.Charge
open Series

structure Heads (r : ℕ) where
  tile : Fin (seeds r) → Plate
  spec : ∀ i, BaseTile (tile i) r
  different : ∀ i j, (tile i).body=(tile j).body → i=j

structure Steps where
  tile : Fin 6 → Plate
  spec : ∀ i, MoreTile (tile i) i
  different : ∀ i j, i ≠ j → (tile i).tag.split (tile j).tag
  skew : ∀ i j, (tile i).tag.skew (tile j).tag

def makeHeads {r : ℕ} (S : Fin (seeds r) → Plate) (a : Fin (seeds r) → ℕ)
    (c : ∀ i, BaseTile (S i) r ∧ stamp (S i).body=a i)
    (u : ∀ i j, a i=a j → i=j) : Heads r :=
  ⟨S,fun i => (c i).1,fun i j e => u i j ((c i).2.symm.trans
    ((congrArg (fun A => stamp A) e).trans (c j).2))⟩

def makeSteps (S : Fin 6 → Plate) (b : Fin 6 → Label)
    (c : ∀ i, MoreTile (S i) i ∧ (S i).tag=b i)
    (u : ∀ i j, (i ≠ j → (b i).split (b j)) ∧ (b i).skew (b j)) : Steps := by
  refine ⟨S,fun i => (c i).1,?_,?_⟩
  · intro i j
    rw [(c i).2,(c j).2]
    exact (u i j).1
  intro i j
  rw [(c i).2,(c j).2]
  exact (u i j).2

end Hex.Honey.Charge
