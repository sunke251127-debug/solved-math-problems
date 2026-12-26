import Shape57
import Matching
import Mathlib.Data.Fintype.Prod

/-! Physical graph of all sides. Axial origin (3,5); centre (2q+r,3r).
At side d we use the black and white endpoints of the d-th side of a cell;
the corners in cyclic order are (0,2),(1,1),(1,-1),(0,-2),(-1,-1),(-1,1). -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Hex.Witness57
open Table
attribute [local instance 2500] Hex.Table.bounded

abbrev Pair := Fin 104
def endpoint (p : Point) (d : Side) (b : Bool) : Point :=
  let x := 2*p.1+p.2
  let y := 3*p.2
  if b then
    if d.val < 2 then (x+1,y+1) else if d.val < 4 then (x,y-2) else (x-1,y+1)
  else
    if d.val = 0 ∨ d.val = 5 then (x,y+2) else if d.val < 3 then (x+1,y-1) else (x-1,y-1)

def vertexCode (i : Pair) (b : Bool) := if b then i.val else 104+i.val
def coord (i : Pair) (b : Bool) : Point :=
  (digit Data.vertexX (vertexCode i b), digit Data.vertexY (vertexCode i b))
def locate (p : Point) : ℕ := digit Data.vertexId (64*p.2+p.1)

def idx (c : Face) (d : Side) (b : Bool) : Pair :=
  pick 103 (if b then Data.startIdx else Data.endIdx) (6*c.val+d.val)

def Edge (i j : Pair) : Prop :=
  ∃ c : Face, ∃ d : Side,
    endpoint (place c) d true = coord i true ∧ endpoint (place c) d false = coord j false

theorem locations : ∀ i : Pair, ∀ b : Bool,
    locate (coord i b) = vertexCode i b + 1 ∧
    (coord i b).2 % 3 = if b then 1 else 2 := by decide +kernel

theorem labels : Function.Injective (fun x : Pair × Bool => coord x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,t⟩ eq
  change coord i b = coord j t at eq
  have h := congrArg locate eq
  rw [(locations i b).1,(locations j t).1] at h
  cases b <;> cases t <;> simp only [vertexCode,Bool.false_eq_true,↓reduceIte] at h <;>
    first | omega | (have he : i = j := Fin.ext (by omega); rw [he])

theorem cover : ∀ c : Face, ∀ d : Side, ∀ b : Bool,
    endpoint (place c) d b = coord (idx c d b) b := by decide +kernel

def matchCell (i : Pair) : Face := pick 56 Data.matchCell i.val
def matchSide (i : Pair) : Side := pick 5 Data.matchSide i.val

theorem match_check : ∀ i : Pair,
    idx (matchCell i) (matchSide i) true = i ∧ idx (matchCell i) (matchSide i) false = i := by
  decide +kernel

theorem geom_edge (c : Face) (d : Side) : Edge (idx c d true) (idx c d false) :=
  ⟨c,d,cover c d true,cover c d false⟩

theorem diag (i : Pair) : Edge i i := by
  have e := geom_edge (matchCell i) (matchSide i)
  rw [(match_check i).1,(match_check i).2] at e
  exact e

theorem vertices (p : Point) :
    (∃ i : Pair, ∃ b, coord i b = p) ↔ (∃ c : Face, ∃ d : Side, ∃ b, endpoint (place c) d b = p) := by
  constructor
  · rintro ⟨i,b,rfl⟩
    obtain ⟨c,d,h,g⟩ := diag i
    exact ⟨c,d,b,by cases b; exact g; exact h⟩
  · rintro ⟨c,d,b,rfl⟩
    exact ⟨idx c d b,b,(cover c d b).symm⟩

theorem sides (i j : Pair) (h : Edge i j) :
    ∃ c : Face, ∃ d : Side, i = idx c d true ∧ j = idx c d false := by
  obtain ⟨c,d,h1,h2⟩ := h
  refine ⟨c,d,?_,?_⟩
  · have e : (i,true) = (idx c d true,true) := labels (h1.symm.trans (cover c d true))
    exact congrArg Prod.fst e
  · have e : (j,false) = (idx c d false,false) := labels (h2.symm.trans (cover c d false))
    exact congrArg Prod.fst e

theorem size : Fintype.card (Pair × Bool) = 208 ∧ Fintype.card Face = 57 := by
  simp [Fintype.card_prod,Pair,Face]

end Hex.Witness57
