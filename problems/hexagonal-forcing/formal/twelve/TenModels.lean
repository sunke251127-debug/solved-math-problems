import GridEquivalence
import SignedPeriod

/-! All ten conjugacy classes of stabilizers occur by order six. The table is executable and does not require a shape archive. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

abbrev Label := ℕ × Bool × Bool × Bool

def palette : Finset Label :=
  {(1,false,false,false),(1,true,false,false),(1,true,true,false),
   (2,false,false,false),(2,false,false,true),(2,true,true,false),(2,true,true,true),
   (3,false,false,false),(3,true,false,false),(6,true,true,false)}

instance gridDecide (k r : ℕ) (b s e : Bool) : Decidable (GridOrders k r b s e) := by
  unfold GridOrders IsHalfTurn.FaceOrder
  infer_instance

def menu (k : ℕ) :=
  palette.filter (fun z => GridOrders k z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem palette_member (v : GridOrders k r b s e) : (r,b,s,e) ∈ palette := by
  have w := in_fine v.1
  have q : e=false ∨ r=2 := by
    cases e
    · exact .inl rfl
    exact .inr ((v.2.mp rfl).1)
  simp only [fineOptions,mem_insert,mem_singleton,Prod.mk.injEq] at w
  rcases w with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    cases e <;> first | decide | simp at q

theorem menu_iff (l : 1≤k) : (r,b,s,e) ∈ menu k ↔
    Realized k (fun A => GridType A r b s e) := by
  rw [grid_spectrum l,menu,mem_filter]
  exact ⟨fun h => h.2,fun t => ⟨palette_member t,t⟩⟩

theorem all_models : palette.card=10 ∧
    menu 1 ∪ menu 2 ∪ menu 3 ∪ menu 4 ∪ menu 5 ∪ menu 6=palette ∧
    (menu 1 ∪ menu 2 ∪ menu 3 ∪ menu 4 ∪ menu 5).card=9 := by
  decide +kernel

theorem palette_iff : (r,b,s,e) ∈ palette ↔
    ∃ k, 1≤k ∧ k≤6 ∧ Realized k (fun A => GridType A r b s e) := by
  constructor
  · intro h
    rw [← all_models.2.1] at h
    simp only [mem_union] at h
    rcases h with ((((h|h)|h)|h)|h)|h
    · exact ⟨1,by decide,by decide,(menu_iff (by decide : 1≤1)).mp h⟩
    · exact ⟨2,by decide,by decide,(menu_iff (by decide : 1≤2)).mp h⟩
    · exact ⟨3,by decide,by decide,(menu_iff (by decide : 1≤3)).mp h⟩
    · exact ⟨4,by decide,by decide,(menu_iff (by decide : 1≤4)).mp h⟩
    · exact ⟨5,by decide,by decide,(menu_iff (by decide : 1≤5)).mp h⟩
    exact ⟨6,by decide,by decide,(menu_iff (by decide : 1≤6)).mp h⟩
  rintro ⟨j,h,_,p⟩
  exact palette_member ((grid_spectrum h).mp p)

end PointGroup

end Hex.Honey
