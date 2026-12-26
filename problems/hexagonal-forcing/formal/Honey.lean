import Matching
import Table

/-! A coordinate-level model of a hexagonal disk and a matching.
The vertical edge on the right of cell (q,r) joins B(q,r) to W(q,r).
The physical points have coordinates B=(2q+r+1,3r+1), W=(2q+r+1,3r-1).
An arbitrary plane graph or unspecified generating relation is not used here. -/
namespace Hex.Honey
abbrev Pt := ℤ × ℤ
abbrev V := Bool × Pt
abbrev Cells := Pt → Prop
abbrev State := V → Bool
def B (p : Pt) : V := (true,p)
def W (p : Pt) : V := (false,p)
def x : Pt := (1,0)
def y : Pt := (0,1)

def dir (i : Fin 6) : Pt :=
  match i.val with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,1)
  | 3 => (-1,0)
  | 4 => (0,-1)
  | _ => (1,-1)

/-- Pair of offsets from the face centre for each of its six sides. -/
def offsets (i : Fin 6) : Pt × Pt :=
  match i.val with
  | 0 => ((0,0),(-1,1))
  | 1 => ((0,0),(0,0))
  | 2 => ((0,-1),(0,0))
  | 3 => ((0,-1),(-1,0))
  | 4 => ((-1,0),(-1,0))
  | _ => ((-1,0),(-1,1))

def Edge (C : Cells) (p q : Pt) := ∃ a, C a ∧ ∃ d : Fin 6,
  p = a + (offsets d).1 ∧ q = a + (offsets d).2
def Live (C : Cells) (v : V) :=
  ∃ p q, Edge C p q ∧ (v = B p ∨ v = W q)
def union (C D : Cells) : Cells := fun p => C p ∨ D p
def shift (t : Pt) (C : Cells) : Cells := fun p => C (p-t)
def move (t : Pt) (v : V) : V := (v.1,v.2+t)
def lineEnd (C : Cells) (o : Pt) : Prop :=
  C o ∧ ∀ a, C a → a.1 ≤ o.1 ∧ (a.1 = o.1 → a.2 ≤ o.2)
def lineStart (C : Cells) (o : Pt) : Prop :=
  C (o+x) ∧ ∀ a, C a → o.1+1 ≤ a.1 ∧ (a.1 = o.1+1 → o.2 ≤ a.2)

def ArcOfSides (C : Cells) (a : Pt) :=
  ∃ s w : Fin 6, 0 < w.val ∧ ∀ d : Fin 6, C (a+dir d) ↔ (d.val+6-s.val)%6 < w.val

/-- Inductive certificate for an embedded disk with h cells.
Add one cell along a nonempty proper arc. A join across a vertical cut
has exactly one common side by the two lexicographic end conditions. -/
inductive Disk : Cells → ℕ → Prop where
  | one (p : Pt) : Disk (fun a => a=p) 1
  | grow {S : Cells} {h} (P : Disk S h) (p : Pt) (fresh : ¬S p) (arc : ArcOfSides S p) :
      Disk (fun a => S a ∨ a=p) (h+1)
  | translate {S : Cells} {h} (P : Disk S h) (t : Pt) : Disk (shift t S) h
  | join {S T : Cells} {h l} (P : Disk S h) (Q : Disk T l) (o : Pt)
      (s : lineEnd S o) (t : lineStart T o) : Disk (union S T) (h+l)

structure Patch where
  C : Cells
  M : Pt → Pt → Prop

def paste (P Q : Patch) : Patch :=
  ⟨union P.C Q.C,fun p q => P.M p q ∨ Q.M p q⟩
def relocate (t : Pt) (P : Patch) : Patch :=
  ⟨shift t P.C,fun p q => P.M (p-t) (q-t)⟩

structure Perfect (P : Patch) : Prop where
  adjacent : ∀ p q, P.M p q → Edge P.C p q
  cover : ∀ p q, Edge P.C p q → (∃ b, P.M p b) ∧ ∃ a, P.M a q
  left : ∀ p q q', P.M p q → P.M p q' → q=q'
  right : ∀ p p' q, P.M p q → P.M p' q → p=p'

def Legal (P : Patch) (f : State) : Prop :=
  (∀ p q, Edge P.C p q → f (B p)=true → f (W q)=true) ∧
  (∀ p q, P.M p q → f (B p)=f (W q))

theorem black {C : Cells} {p q} (h : Edge C p q) : Live C (B p) :=
  ⟨p,q,h,Or.inl rfl⟩
theorem white {C : Cells} {p q} (h : Edge C p q) : Live C (W q) :=
  ⟨p,q,h,Or.inr rfl⟩

theorem edge_union {S T : Cells} {p q} :
    Edge (union S T) p q ↔ Edge S p q ∨ Edge T p q := by
  constructor
  · rintro ⟨a,h,d,r,t⟩
    rcases h with h|h
    · exact Or.inl ⟨a,h,d,r,t⟩
    · exact Or.inr ⟨a,h,d,r,t⟩
  · rintro (⟨a,h,z⟩|⟨a,h,z⟩)
    · exact ⟨a,Or.inl h,z⟩
    · exact ⟨a,Or.inr h,z⟩

theorem live_union {S T : Cells} {v} :
    Live (union S T) v ↔ Live S v ∨ Live T v := by
  constructor
  · rintro ⟨p,q,h,k⟩
    exact (edge_union.mp h).elim (fun a => Or.inl ⟨p,q,a,k⟩) (fun b => Or.inr ⟨p,q,b,k⟩)
  · rintro (⟨p,q,h,k⟩|⟨p,q,h,k⟩)
    · exact ⟨p,q,edge_union.mpr (Or.inl h),k⟩
    · exact ⟨p,q,edge_union.mpr (Or.inr h),k⟩

theorem legal_paste {P Q : Patch} {f} :
    Legal (paste P Q) f ↔ Legal P f ∧ Legal Q f := by
  constructor
  · intro h
    exact ⟨⟨fun p q a => h.1 _ _ (edge_union.mpr (Or.inl a)),fun p q a => h.2 p q (Or.inl a)⟩,
      ⟨fun p q a => h.1 _ _ (edge_union.mpr (Or.inr a)),fun p q a => h.2 p q (Or.inr a)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun p q e => (edge_union.mp e).elim (a.1 p q) (b.1 p q),
      fun p q e => e.elim (a.2 p q) (b.2 p q)⟩

theorem Legal.eqOn {P : Patch} {f g} (h : Legal P f) (t : Perfect P)
    (same : ∀ v, Live P.C v → g v=f v) : Legal P g := by
  constructor
  · intro p q e
    rw [same _ (black e),same _ (white e)]
    exact h.1 _ _ e
  · intro p q e
    rw [same _ (black (t.adjacent _ _ e)),same _ (white (t.adjacent _ _ e))]
    exact h.2 _ _ e

end Hex.Honey
