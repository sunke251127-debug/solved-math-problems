import SymTips

/-! The eleven rows form disjoint predicates on actual finite sets of cells. Neither a matching nor an orientation needs to be fixed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open World

def HasRow16 (A : Finset Pt) (z : RootData) :=
  Optimal A 16 ∧ ∃ D : World, D.A=A ∧ ∃ r, D.gap r=1 ∧ D.rootData r=z

theorem optimal_row16 (a : Optimal A 16) : ∃ z, HasRow16 A z := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=3) a
  exact ⟨_,a,D,rfl,r,g,rfl⟩

variable {u v : RootData}

theorem HasRow16.member (x : HasRow16 A u) : u ∈ rows16 := by
  obtain ⟨a,D,rfl,r,g,rfl⟩ := x
  exact D.in_rows16 a g

theorem HasRow16.same (x : HasRow16 A u) (y : HasRow16 B v) (e : Congruent A B) : u=v := by
  obtain ⟨a,D,rfl,r,g,rfl⟩ := x
  obtain ⟨b,E,rfl,h,w,rfl⟩ := y
  exact (signature_intrinsic (n:=3) (by decide) a b e g w).symm

theorem Congruent.row16 (e : Congruent A B) (x : HasRow16 A u) : HasRow16 B u := by
  obtain ⟨v,y⟩ := optimal_row16 (e.convey x.1)
  exact (x.same y e).symm ▸ y

theorem rows_partition16 : Optimal A 16 ↔ ∃! z, z ∈ rows16 ∧ HasRow16 A z := by
  constructor
  · intro a
    obtain ⟨u,h⟩ := optimal_row16 a
    exact ⟨u,⟨h.member,h⟩,fun _ q => q.2.same h (Congruent.refl A)⟩
  rintro ⟨_,⟨_,a⟩,_⟩
  exact a.1

theorem HasRow16.sym (x : HasRow16 A u) (s : ¬Asymmetric A) :
    u=(6,2,2,0) ∨ u=(6,4,4,2) := by
  obtain ⟨a,D,rfl,r,g,rfl⟩ := x
  exact D.sym_rows16 a g s

theorem HasRow16.rigid (x : HasRow16 A u) (p : u≠(6,2,2,0)) (q : u≠(6,4,4,2)) :
    Asymmetric A := by
  by_contra s
  exact q ((x.sym s).resolve_left p)

end Hex.Honey
