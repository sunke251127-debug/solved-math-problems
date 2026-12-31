import RoomTally
import RoomBend

/-! The singleton and the ubiquitous two-cell terminal. All inertia values are measured on occupied cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

theorem one_value (a : Optimal D.A 1) (t : D.Gate) : inertia (D.room t.val)=0 := by
  have c := a.2.2.2
  rw [formula] at c
  have n := card_pos.mpr (D.end_non (D.gate t))
  have s := card_le_card (D.room_sub t.val)
  have h : D.A.card=1 := c.trans (by decide)
  obtain ⟨x,e⟩ := card_eq_one.mp (by omega : (D.room t.val).card=1)
  simp [e,inertia,radius2]

theorem one_iff : RealAt 1 m ↔ m=0 := by
  constructor
  · rintro ⟨_,a,D,rfl,t,e⟩
    exact e.symm.trans (one_value (D:=D) a t)
  rintro rfl
  obtain ⟨A,h,b,f,g⟩ := (graph_minimum (by decide : 1≤1)).1
  have a : Optimal A 1 := ⟨b,f,g,h⟩
  obtain ⟨M,w⟩ := f
  let D : World := ⟨A,M,flat_iff_holeFree.mpr b,w⟩
  have l : Lower (OrderStates D.le) 1 := g ▸ D.firm (witness_iff D.A)
  obtain ⟨u,c⟩ := card_pos.mp (show 1≤(D.starts true).card from D.law.first_bound l)
  let t : D.Gate := ⟨u,D.inTops.mpr (D.in_gate c)⟩
  exact ⟨A,a,D,rfl,t,one_value (D:=D) a t⟩

theorem private_sure (hk : 2≤k) (a : Optimal A k) : Bears A 2 := by
  obtain ⟨M,w⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,w⟩
  by_cases b : 3≤k
  · obtain ⟨t,r⟩ := (D.many_private b a).2
    have n := (D.at_fork 1).mp r
    rcases number (D:=D) b a t with q|q|q
    · exact ⟨D,rfl,t,q.1⟩
    · exact False.elim (by have := q.2;omega)
    exact False.elim (by have := q.2;omega)
  have y := D.gates_lower hk (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card D.Gate)
  exact ⟨D,rfl,t,small_mark (D:=D) a hk (by omega) t⟩

theorem two_all (hk : 2≤k) : RealAt k 2 := by
  obtain ⟨A,h,b,f,g⟩ := (graph_minimum (show 1≤k by omega)).1
  have a : Optimal A k := ⟨b,f,g,h⟩
  exact ⟨A,a,private_sure hk a⟩

end Grow.Rooms

end Hex.Honey
