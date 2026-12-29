import JointLimit
import JointSupport

/-! Equality in the order budget forces one order of each of two progressions. Only two optional orders can be appended. -/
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

def First (x : ℕ) := 9≤x ∧ x%8=1
def Second (y : ℕ) := 18≤y ∧ y%16=2
def Third (z : ℕ) := 30≤z ∧ z%24=6

theorem required_roles (h : PositiveOrders S)
    (u : (collected S).card=S.card+19) :
    Set.InjOn role (↑S) ∧ 4 ∉ S.image role ∧ (∃ y ∈ S, Second y) ∧ (∃ z ∈ S, Third z) := by
  obtain ⟨i,_,_,a,w⟩ := (collect_eq h).mp u
  have v (j : ℕ) (b : j ∈ S) : role j≠4 := fun c => a (mem_image.mpr ⟨j,b,c⟩)
  refine ⟨card_image_iff.mp i,a,?_,?_⟩
  · obtain ⟨j,b,m⟩ := collect_iff.mp (w spare_size.2.1)
    have d := (double_table _ (sample_bounds (h j b))).1
    rw [sample_role,← sample_eq j] at d
    obtain ⟨t,p⟩ := d m (v j b)
    have r := (role_spec j).2.2.1.mp t
    have l := sample_mod j
    exact ⟨j,b,r.1,by omega⟩
  obtain ⟨j,b,m⟩ := collect_iff.mp (w spare_size.2.2)
  have d := (double_table _ (sample_bounds (h j b))).2
  rw [sample_role,← sample_eq j] at d
  obtain ⟨t,p⟩ := d m (v j b)
  have r := (role_spec j).2.2.2.1.mp t
  have l := sample_mod j
  exact ⟨j,b,by omega,by omega⟩

theorem enough_roles (h : PositiveOrders S)
    (i : Set.InjOn role (↑S)) (a : 4 ∉ S.image role)
    (by' : y ∈ S) (ty : Second y) (bz : z ∈ S) (tz : Third z) :
    (collected S).card=S.card+19 := by
  obtain ⟨ly,my⟩ := ty
  obtain ⟨lz,mz⟩ := tz
  refine (collect_eq h).mpr ⟨card_image_iff.mpr i,mem_image.mpr
    ⟨y,by',(role_spec y).2.2.1.mpr ⟨ly,by omega⟩⟩,mem_image.mpr
    ⟨z,bz,(role_spec z).2.2.2.1.mpr (by omega)⟩,a,?_⟩
  intro w b
  rcases mem_union.mp (two_supply b) with d|d
  · exact collect_iff.mpr ⟨y,by',supply_edge ly my d⟩
  exact collect_iff.mpr ⟨z,bz,supply_triple lz mz d⟩

end Ternary

end Hex.Honey
