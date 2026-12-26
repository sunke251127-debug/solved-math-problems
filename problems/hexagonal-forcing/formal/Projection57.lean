import Graph57
import Collapse
import Modules

/-! The 32 fibres have both an inward and an outward arborescence.
Every one of the 36 proposed inequalities is witnessed by a side.
In the other direction every side is a path with at most two steps. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Hex.Witness57
open Table Modules
attribute [local instance 2500] Hex.Table.bounded

abbrev Block := Fin 32
abbrev Rule := Fin 36

def group (i : Pair) : Block := pick 31 Data.group i.val
def root (a : Block) : Pair := pick 103 Data.leader a.val
def src (e : Rule) : Block := pick 31 Data.src e.val
def dst (e : Rule) : Block := pick 31 Data.dst e.val
def Raw : Family Block := fun f => ∀ e, le (f (src e)) (f (dst e))

theorem leaders : ∀ a : Block, group (root a) = a := by decide +kernel

def nearRoot (rev : Bool) (i : Pair) : Pair :=
  pick 103 (if rev then Data.prev else Data.next) i.val
def dist (rev : Bool) (i : Pair) := digit (if rev then Data.depth else Data.height) i.val
def pathFace (rev : Bool) (i : Pair) := pick 56 (if rev then Data.prevCell else Data.nextCell) i.val
def pathSide (rev : Bool) (i : Pair) := pick 5 (if rev then Data.prevSide else Data.nextSide) i.val

theorem trees : ∀ rev : Bool, ∀ i : Pair,
    let j := nearRoot rev i
    let c := pathFace rev i
    let d := pathSide rev i
    i = root (group i) ∨
    (dist rev j < dist rev i ∧ group j = group i ∧
     idx c d true = (if rev then j else i) ∧ idx c d false = (if rev then i else j)) := by
  decide +kernel

theorem toward {f : Pair → Bool} (hf : OrderStates Edge f) (rev : Bool) (i : Pair) :
    if rev then le (f (root (group i))) (f i) else le (f i) (f (root (group i))) := by
  rcases trees rev i with h|⟨lt,eq,h,g⟩
  · rw [← h]
    simp only [ite_self]
    exact id
  have p := geom_edge (pathFace rev i) (pathSide rev i)
  rw [h,g] at p
  have a := toward hf rev (nearRoot rev i)
  rw [eq] at a
  cases rev
  · exact fun x => a (hf _ _ p x)
  · exact fun x => hf _ _ p (a x)
termination_by dist rev i

theorem constant {f : Pair → Bool} (hf : OrderStates Edge f) (i : Pair) :
    f i = f (root (group i)) :=
  Bool.eq_iff_iff.mpr ⟨toward hf false i,toward hf true i⟩

def arcFace (e : Rule) := pick 56 Data.arcCell e.val
def arcSide (e : Rule) := pick 5 Data.arcSide e.val
theorem real : ∀ e : Rule,
    group (idx (arcFace e) (arcSide e) true) = src e ∧
    group (idx (arcFace e) (arcSide e) false) = dst e := by decide +kernel

theorem complete (f : Pair → Bool) (hf : OrderStates Edge f) :
    ∃ g, Raw g ∧ f = g ∘ group := by
  refine ⟨f ∘ root,?_,funext (constant hf)⟩
  intro e
  have edge := geom_edge (arcFace e) (arcSide e)
  have a := hf _ _ edge
  rw [constant hf (idx _ _ true), constant hf (idx _ _ false),(real e).1,(real e).2] at a
  exact a

def via (c : Face) (d : Side) := pick 31 Data.mid (6*c.val+d.val)
def firstHop (c : Face) (d : Side) := pick 35 Data.firstHop (6*c.val+d.val)
def secondHop (c : Face) (d : Side) := pick 35 Data.secondHop (6*c.val+d.val)
abbrev Good (x y : Block) (e : Rule) := x = y ∨ (x=src e ∧ y=dst e)

theorem paths : ∀ c : Face, ∀ d : Side,
    Good (group (idx c d true)) (via c d) (firstHop c d) ∧
    Good (via c d) (group (idx c d false)) (secondHop c d) := by decide +kernel

theorem step {g : Block → Bool} (hg : Raw g) {x y : Block} {e : Rule}
    (h : Good x y e) : le (g x) (g y) := by
  rcases h with rfl|⟨rfl,rfl⟩
  · exact id
  · exact hg e

theorem sound (g : Block → Bool) (hg : Raw g) : OrderStates Edge (g ∘ group) := by
  intro i j h
  obtain ⟨c,d,rfl,rfl⟩ := sides i j h
  exact fun a => step hg (paths c d).2 (step hg (paths c d).1 a)

theorem reduction (n : ℕ) : Bipartite.VertexWitness Edge n ↔ Upper Raw n := by
  rw [Bipartite.forcing_iff diag]
  exact compress group (fun a => ⟨root a,leaders a⟩) sound complete n

end Hex.Witness57
