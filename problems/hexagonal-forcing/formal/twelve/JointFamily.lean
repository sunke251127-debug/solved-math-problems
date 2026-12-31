import JointEquality

/-! An exact description of the best choices of two, three and four distinct orders. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {S : Finset ℕ} {x y z : ℕ}

theorem distinct_slots (a : First x) (b : Second y) (c : Third z) :
    Set.InjOn role (↑({1,x,y,z} : Finset ℕ)) ∧ 4 ∉ ({1,x,y,z} : Finset ℕ).image role := by
  have w := (role_spec 1).1.mpr rfl
  have u := (role_spec x).2.1.mpr a
  have t := (role_spec y).2.2.1.mpr (by unfold Second at b;omega)
  have m := (role_spec z).2.2.2.1.mpr (by unfold Third at c;omega)
  constructor
  · intro i hi j hj e
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> omega
  simp [w,u,t,m]

def Tight (S : Finset ℕ) :=
  ∃ x y z, First x ∧ Second y ∧ Third z ∧ y ∈ S ∧ z ∈ S ∧ S ⊆ {1,x,y,z}

theorem best_choices (h : PositiveOrders S) :
    (collected S).card=S.card+19 ↔ Tight S := by
  constructor
  · intro e
    obtain ⟨i,u,⟨y,hy,b⟩,⟨z,hz,c⟩⟩ := required_roles h e
    have p : ∃ x, First x ∧ ∀ j ∈ S, role j=1 → j=x := by
      by_cases v : 1 ∈ S.image role
      · obtain ⟨x,hx,t⟩ := mem_image.mp v
        exact ⟨x,(role_spec x).2.1.mp t,fun _ a d => i a hx (d.trans t.symm)⟩
      exact ⟨9,⟨by decide,by decide⟩,fun j hj w => False.elim (v (mem_image.mpr ⟨j,hj,w⟩))⟩
    obtain ⟨x,a,w⟩ := p
    refine ⟨x,y,z,a,b,c,hy,hz,?_⟩
    have ry := (role_spec y).2.2.1.mpr (by unfold Second at b;omega)
    have rz := (role_spec z).2.2.2.1.mpr (by unfold Third at c;omega)
    intro j hj
    have q : role j≠4 := fun t => u (mem_image.mpr ⟨j,hj,t⟩)
    have l := (role_spec j).2.2.2.2
    simp only [mem_insert,mem_singleton]
    rcases show role j=0 ∨ role j=1 ∨ role j=2 ∨ role j=3 by omega with d|d|d|d
    · exact Or.inl ((role_spec j).1.mp d)
    · exact Or.inr (Or.inl (w _ hj d))
    · exact Or.inr (Or.inr (Or.inl (i hj hy (d.trans ry.symm))))
    exact Or.inr (Or.inr (Or.inr (i hj hz (d.trans rz.symm))))
  rintro ⟨x,y,z,a,b,c,hy,hz,v⟩
  obtain ⟨i,u⟩ := distinct_slots a b c
  exact enough_roles h (i.mono (coe_subset.mpr v)) (fun f => u (by
    obtain ⟨j,hj,m⟩ := mem_image.mp f
    exact mem_image.mpr ⟨j,v hj,m⟩)) hy b hz c

end Ternary

end Hex.Honey
