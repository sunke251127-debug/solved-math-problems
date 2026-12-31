import DeltaCross

/-! The visible multiset also remembers the two strictly positive parts of the smaller central width. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {Z : Multiset ℕ}

def Leaves (h a b : ℕ) (Z : Multiset ℕ) :=
  ∃ u v : ℕ, 0<u ∧ 0<v ∧ u+v=a ∧ u%35=0 ∧ v%35=0 ∧
    Z={b,h-(b-a),h-v,h-u}

theorem split_leaves (p : Strip h 0 a X) (q : Strip h 0 b Y) (t : a<b)
    (s : a+b<h) (e : X+Y=a ::ₘ (h-a) ::ₘ Z) : Leaves h a b Z := by
  have k : h-a ∈ X+Y := by rw [e];simp
  have f : h-a ∈ Y := (Multiset.mem_add.mp k).resolve_left (fun m => by
    have := p.members (by omega) m
    omega)
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem f
  have o := (q.other s).2
  obtain ⟨u,v,i,j,w,x,y,rfl⟩ := p
  refine ⟨v,u,j,i,by omega,y,x,?_⟩
  change (a ::ₘ ({h-u,h-v} : Multiset ℕ)) + ((h-a) ::ₘ V)=_ at e
  rw [Multiset.cons_add,Multiset.add_cons] at e
  have m := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp e)
  rw [← m,add_comm,o]
  change (b ::ₘ ((h-(b-a)) ::ₘ (0 : Multiset ℕ))) + _ = _
  rw [Multiset.cons_add,Multiset.cons_add,zero_add]
  rfl

end Shores.Delta
end Hex.Honey
