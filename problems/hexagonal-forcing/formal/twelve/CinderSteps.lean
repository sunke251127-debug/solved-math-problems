import CinderMap

/-! Encode consecutive gaps of the sorted list as a lattice point, retaining the boundary face when the two larger parts coincide. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def box (n h a b c : ℕ) : Finset TrioKey :=
  (cube n).filter fun l => h+a*l.1+b*l.2.1+c*l.2.2 ≤ n

def wall (n : ℕ) : Finset TrioKey :=
  (box n 9 5 4 1).filter fun l => l.2.2=0

def staircase (a b : ℕ) (l : TrioKey) : TrioKey :=
  (1+l.1,1+l.1+a+l.2.1,1+l.1+a+l.2.1+b+l.2.2)

theorem stairs_inj (a b : ℕ) : Function.Injective (staircase a b) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e
  simp only [staircase,Prod.mk.injEq] at e ⊢
  omega

theorem stairs_mem (a b : ℕ) (S : Finset TrioKey) :
    (x,y,z) ∈ S.image (staircase a b) ↔
    0<x ∧ x+a≤y ∧ y+b≤z ∧ (x-1,y-x-a,z-y-b) ∈ S := by
  constructor
  · intro p
    obtain ⟨⟨i,j,k⟩,q,e⟩ := mem_image.mp p
    simp only [staircase,Prod.mk.injEq] at e
    refine ⟨by omega,by omega,by omega,?_⟩
    rwa [show x-1=i by omega,show y-x-a=j by omega,show z-y-b=k by omega]
  rintro ⟨i,j,k,p⟩
  refine mem_image.mpr ⟨_,p,?_⟩
  simp only [staircase,Prod.mk.injEq]
  omega

theorem box_mem (h a b c : ℕ) : (x,y,z) ∈ box n h a b c ↔
    (x≤n ∧ y≤n ∧ z≤n) ∧ h+a*x+b*y+c*z≤n := by
  rw [box,mem_filter,cube_mem]

theorem shell_mem : (x,y,z) ∈ (box n 5 5 3 1).image (staircase 0 0) ↔
    SortedFit n x y z := by
  rw [stairs_mem,box_mem]
  unfold SortedFit
  omega

theorem middle_mem : (x,y,z) ∈ (box n 7 5 3 2).image (staircase 0 1) ↔
    0<x ∧ x≤y ∧ y<z ∧ 2*x+y+2*z≤n := by
  rw [stairs_mem,box_mem]
  omega

theorem corner_mem : (x,y,z) ∈ (wall n).image (staircase 1 0) ↔
    0<x ∧ x<y ∧ y=z ∧ x+4*y≤n := by
  rw [stairs_mem,wall,mem_filter,box_mem]
  change (0<x ∧ x+1≤y ∧ y+0≤z ∧ _ ∧ z-y-0=0) ↔ _
  omega

theorem inner_mem : (x,y,z) ∈ (box n 11 5 4 2).image (staircase 1 1) ↔
    SortedFit n x y z ∧ Third n x y z := by
  rw [stairs_mem,box_mem]
  unfold SortedFit Third
  omega

end Shores.Five
end Hex.Honey
