import SpotRestore

/-! Forget the order of the board. Every possible completion of the same contact set is still attainable at each feasible order. Only the surrounding shape has to change. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {l : ℕ} {X Y P : Finset Pt}

def Admissible (P X : Finset Pt) := ∃ k, 2≤k ∧ Possible k P X

theorem change_order (hk : 2≤k) (l0 : 2≤l) (a : Possible k P X) (b : Possible l P Y) :
    Possible k P Y := by
  obtain ⟨u,h,r,e⟩ := read_contacts hk a
  obtain ⟨D,t,z,rfl,rfl⟩ := b
  obtain ⟨v,d,g⟩ := pattern_here l0 t z
  have i : v=u := List.inj_on_of_nodup_map spot_simple d h
    ((visible_label g).2.trans e.invariant.symm)
  subst v
  obtain ⟨_,_,F,w,q⟩ := g
  exact (show Possible k _ _ from by
    have a := ((canonical hk h).mpr r).move F
    rwa [← w,← q] at a)

theorem all_orders (hk : 2≤k) (a : Possible k P X) :
    Admissible P Y ↔ Possible k P Y :=
  ⟨fun ⟨_,l,b⟩ => change_order hk l a b, fun b => ⟨k,hk,b⟩⟩

theorem absolute_count (f : ∃ X, Admissible P X) :
    ∃ C : Finset (Finset Pt), C.card=ambiguity P.card ∧ ∀ X, X ∈ C ↔ Admissible P X := by
  obtain ⟨X,k,h,a⟩ := f
  obtain ⟨C,d,e⟩ := exact_ambiguity h ⟨_,a⟩
  exact ⟨C,d,fun Y => (e Y).trans (all_orders h a).symm⟩

theorem absolute_three (n : P.card=3) (a : Admissible P X) (b : Admissible P Y) : X=Y := by
  obtain ⟨_,h,u⟩ := a
  exact three_restore h n u ((all_orders h u).mp b)

theorem pin_type (a : Admissible P X) (b : Admissible P Y) : Congruent X Y := by
  obtain ⟨_,h,D,r,t,rfl,rfl⟩ := a
  obtain ⟨_,j,E,s,u,rfl,o⟩ := b
  obtain ⟨v,d,g⟩ := pattern_here h r t
  obtain ⟨w,m,l⟩ := pattern_here j s u
  have i : w=v := List.inj_on_of_nodup_map spot_simple m d
    ((visible_label l).2.trans ((congrArg inertia o).trans (visible_label g).2.symm))
  subst w
  obtain ⟨_,_,F,z,_⟩ := g
  obtain ⟨_,_,G,w,_⟩ := l
  exact (show Congruent v.1.toFinset _ from ⟨_,F,z⟩).symm.trans ⟨_,G,w⟩

end Grow.Rooms

end Hex.Honey
