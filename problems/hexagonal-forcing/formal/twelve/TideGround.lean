import TideIndex

/-! Remove all terminals picked out by the seven windows. The remaining components and the spots on their boundary are precisely the original regions and incidences. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {i j : D.Area} {t u : D.Gate}

noncomputable def ground (A : Finset Pt) :=
  A.filter fun p => ¬∃ X, p ∈ X ∧ ∃ u ∈ patterns, WindowAt A X u

theorem ground_eq (hk : 2≤k) (a : Optimal D.A k) : ground D.A=D.rest := by
  ext p
  rw [ground,mem_filter,World.rest,mem_sdiff]
  apply and_congr_right
  intro _
  apply not_congr
  rw [D.terminals.at_all]
  constructor
  · rintro ⟨X,r,u,b,w⟩
    obtain ⟨t,rfl⟩ := detect (D:=D) hk a b w
    exact ⟨t,r⟩
  rintro ⟨t,h⟩
  exact ⟨_,h,pattern_here hk a t⟩

theorem pin_region (hk : 2≤k) (a : Optimal D.A k) (h : p ∈ i.val) :
    _root_.Hex.Honey.component (ground D.A) p=i.val := by
  rw [ground_eq hk a]
  obtain ⟨x,_,w⟩ := component_orbit D.rest i
  rw [← w] at h ⊢
  exact (component_eq (in_component.mp h).2).symm

theorem spots_at (hk : 3≤k) (a : Optimal D.A k)
    (h : p ∈ spots D.A (D.room t.val)) :
    ∃ i, Inc D i t p (basin D.A (D.room t.val) p) := by
  have c : Contact D.A (D.room t.val) p := ⟨pattern_here (by omega) a t,h⟩
  obtain ⟨i,u,z,b⟩ := c.recover hk a
  have w : u=t := by
    obtain ⟨x,m,_⟩ := b.2.1
    exact D.terminals.unique_cell m (show x ∈ D.room t.val from z ▸ m)
  exact ⟨i,w ▸ b⟩

theorem pin_from (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.adjacentAreas t) :
    ∃ p ∈ spots D.A (D.room t.val), Inc D i t p (basin D.A (D.room t.val) p) := by
  obtain ⟨x,m,y,n,f⟩ := (D.split.adj i t).mp ((D.split.at_i i t).mp (D.at_area.mp h))
  obtain ⟨R,S,g⟩ := D.tree_cut h
  have b : Inc D i t x (D.sectionCells R S) := ⟨m,⟨y,n,f⟩,R,S,g,rfl⟩
  exact ⟨x,(b.contact hk a).2,by rwa [b.basin_eq hk a]⟩

theorem spot_iff (hk : 3≤k) (a : Optimal D.A k) :
    (∃ p ∈ spots D.A (D.room t.val), p ∈ i.val) ↔ i ∈ D.adjacentAreas t := by
  constructor
  · rintro ⟨p,m,n⟩
    obtain ⟨j,b⟩ := spots_at hk a m
    exact (D.split.C.unique_cell b.1 n) ▸ b.member
  intro l
  obtain ⟨p,m,v⟩ := pin_from hk a l
  exact ⟨p,m,v.1⟩

end Shores

end Hex.Honey
