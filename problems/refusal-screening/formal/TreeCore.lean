import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
A labelled bipartite tree. The two centres have names left and right.
The other side consists of anchors, pairs of leaves (i,b), and two keys.
For state (x,a), left sees every anchor, (i,x i), and key a.
Right sees both keys and (i,!x i). A question asks if a vertex set hits
every edge. Encoding by five disjoint parts gives an exact cardinality.
-/
namespace Screening.TreeTests
open Finset

structure Test (ι : Type) where
  left : Bool
  right : Bool
  anchors : Finset ι
  keys : Finset Bool
  slots : Finset (ι × Bool)

abbrev State (ι : Type) := (ι → Bool) × Bool
variable {ι : Type}

def cost (D : Test ι) :=
  (if D.left then 1 else 0) + (if D.right then 1 else 0) +
    D.anchors.card + D.keys.card + D.slots.card

def hit (D : Test ι) (z : State ι) : Prop :=
  (D.left=true ∨ ((∀ i, i ∈ D.anchors) ∧ z.2 ∈ D.keys ∧ ∀ i, (i,z.1 i) ∈ D.slots)) ∧
  (D.right=true ∨ ((∀ b, b ∈ D.keys) ∧ ∀ i, (i,!z.1 i) ∈ D.slots))

def detects (D : Test ι) :=
  ∃ x : ι → Bool, ∃ a : Bool, hit D (x,a) ∧ ¬hit D (x,!a)

def agrees (A : Finset (Test ι)) (x y : State ι) :=
  ∀ D ∈ A, (hit D x ↔ hit D y)

def learns (A : Finset (Test ι)) :=
  ∀ x y : State ι, agrees A x y → x=y

def legal (A : Finset (Test ι)) (b : ℕ) := ∀ D ∈ A, cost D ≤ b

theorem insensitive {D : Test ι} (h : ¬detects D) (x : ι → Bool) (a b : Bool) :
    hit D (x,a) ↔ hit D (x,b) := by
  have f (p q : Bool) (u : hit D (x,p)) : hit D (x,q) := by
    by_cases eq : p=q
    · exact eq ▸ u
    have d : q = !p := by cases p <;> cases q <;> simp_all
    rw [d]
    exact Classical.byContradiction (fun v => h ⟨x,p,u,v⟩)
  exact ⟨f a b, f b a⟩

theorem switches {D : Test ι} {x : ι → Bool} {a : Bool}
    (v : hit D (x,a)) (w : ¬hit D (x,!a)) :
    D.left=false ∧ D.right=true ∧ (∀ i, i ∈ D.anchors) ∧ D.keys={a} ∧
       ∀ i, (i,x i) ∈ D.slots := by
  have d : D.left=false := by
    cases e : D.left
    · rfl
    exact (w ⟨.inl e,v.2⟩).elim
  obtain ⟨l,r⟩ := v
  rcases l with p|⟨h,u,t⟩
  · rw [d] at p
    contradiction
  have g : (!a) ∉ D.keys := fun z => w ⟨.inr ⟨h,z,t⟩,r⟩
  have j : D.right=true := r.resolve_right (fun f => g (f.1 (!a)))
  refine ⟨d,j,h,?_,t⟩
  ext b
  rw [mem_singleton]
  constructor
  · intro n
    by_contra k
    have eq : b = !a := by cases a <;> cases b <;> simp_all
    exact g (eq ▸ n)
  exact fun e => e.symm ▸ u

theorem test_shape {D : Test ι} (h : detects D) :
    ∃ a : Bool, D.left=false ∧ D.right=true ∧ (∀ i, i ∈ D.anchors) ∧ D.keys={a} ∧
      ∀ z : State ι, hit D z → z.2=a ∧ ∀ i, (i,z.1 i) ∈ D.slots := by
  obtain ⟨x,a,p,q⟩ := h
  obtain ⟨f,g,u,v,_⟩ := switches p q
  refine ⟨a,f,g,u,v,?_⟩
  intro z e
  rcases e.1 with d|⟨_,r,t⟩
  · rw [f] at d
    contradiction
  exact ⟨by simpa [v] using r,t⟩

end Screening.TreeTests
