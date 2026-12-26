import Data57
/-! A disk certificate in axial coordinates. Each new face meets its
predecessors exactly on a nonempty proper run of consecutive sides.
The six neighbours are written in positive cyclic order. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Hex.Witness57
open Table
attribute [local instance 2500] Hex.Table.bounded

abbrev Face := Fin 57
abbrev Side := Fin 6
abbrev Point := ℕ × ℕ

def place (i : Face) : Point := (digit Data.faceQ i.val, digit Data.faceR i.val)
def neighbour (p : Point) (d : Side) : Point :=
  let (q,r) := p
  match d.val with
  | 0 => (q+1,r)
  | 1 => (q,r+1)
  | 2 => (q-1,r+1)
  | 3 => (q-1,r)
  | 4 => (q,r-1)
  | _ => (q+1,r-1)

def tag (p : Point) : ℕ := digit Data.faceId (16*p.1+p.2)
def first (i : Face) : Side := pick 5 Data.beginAt i.val
def width (i : Face) : Side := pick 5 Data.span i.val

theorem cell_check : ∀ i : Face,
    tag (place i) = i.val + 1 ∧ 0 < (place i).1 ∧ 0 < (place i).2 ∧
    (0 < i.val → 0 < (width i).val) := by decide +kernel

theorem index_check : ∀ i : Face, ∀ d : Side,
    let p := neighbour (place i) d
    let a := tag p
    (0 < a → a ≤ 57 ∧ place (pick 56 a 0 - 1) = p) ∧
    ((0 < a ∧ a ≤ i.val) ↔ (d.val+6-(first i).val)%6 < (width i).val) := by
  decide +kernel

def Shelling {n : ℕ} (P : Fin n → Point) : Prop :=
  Function.Injective P ∧ (∀ i, 0 < (P i).1 ∧ 0 < (P i).2) ∧
  ∀ i, 0 < i.val → ∃ s w : Side, 0 < w.val ∧ ∀ d : Side,
    (∃ j : Fin n, j.val < i.val ∧ P j = neighbour (P i) d) ↔ (d.val+6-s.val)%6 < w.val

theorem disk : Shelling place := by
  refine ⟨?_,fun i => ⟨(cell_check i).2.1,(cell_check i).2.2.1⟩,?_⟩
  · intro i j h
    have e := congrArg tag h
    rw [(cell_check i).1,(cell_check j).1] at e
    exact Fin.ext (Nat.succ.inj e)
  intro i hi
  refine ⟨first i,width i,(cell_check i).2.2.2 hi,?_⟩
  intro d
  let p := neighbour (place i) d
  obtain ⟨h,w⟩ := index_check i d
  rw [← w]
  constructor
  · rintro ⟨j,hj,e⟩
    rw [← e,(cell_check j).1]
    omega
  · rintro ⟨ha,hb⟩
    let j := pick 56 (tag p) 0 - 1
    have he : place j = p := (h ha).2
    refine ⟨j,?_,he⟩
    have hj := (cell_check j).1
    rw [he] at hj
    change tag p ≤ i.val at hb
    omega

end Hex.Witness57
