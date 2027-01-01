import TwigCount
import RadialStencil

/-! Finite flood certificates with an explicit nonempty window do not require the isolated new bank to be optimal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

theorem stamp_local {r : Ticket} {b : Cut} (v : r.Valid A)
    (a : r.room.Nonempty) (m : b ∈ r.blocks) (M : Loads) :
    totalAt (M.map Prod.snd) (stamp (M.map Prod.fst) b) =
      (basin A r.room b.1).card + charge (basin A r.room b.1) M := by
  obtain ⟨x,j⟩ := a
  obtain ⟨u,z⟩ := v.2.2.2.2.2 b m
  have g : basin A r.room b.1=b.2.toFinset := by
    ext p
    rw [basin,mem_biUnion]
    constructor
    · rintro ⟨y,m,f⟩
      rwa [u.full (z m)] at f
    intro f
    exact ⟨x,j,by rwa [u.full (z j)]⟩
  rw [g,List.toFinset_card_of_nodup u.1]
  exact congrArg (b.2.length + ·) (tap_charge b.2 M)

theorem print_local {r : Ticket} (v : r.Valid A) (a : r.room.Nonempty) (M : Loads) :
    panel A r.room M =
      ↑((printOf (M.map Prod.fst) r).map (totalAt (M.map Prod.snd))) := by
  have hx : r.pins.toFinset.val=↑r.pins := by
    change (↑r.pins.dedup : Multiset Pt)=_
    rw [List.dedup_eq_self.mpr v.2.2.2.1]
  rw [panel,v.2.2.2.2.1,hx]
  simp only [Ticket.pins,Multiset.map_coe,printOf,List.map_map]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  exact List.map_congr_left fun _ i => (stamp_local v a i M).symm


theorem piece_stencil {Z : List Ticket} {T : List Stencil}
    (v : ∀ r ∈ Z, r.Valid piece ∧ r.room.Nonempty ∧ (0 : Pt) ∉ r.room)
    (z : Z.length=8) (d : (Z.map Ticket.room).Nodup)
    {P : List Pt} (h : Z.map (printOf P)=T) {V : List ℕ}
    (p : M.map Prod.fst=P) (e : M.map Prod.snd=V) (t : Gauge) :
    bank piece 0 M t=estimate V t T := by
  have f : (Z.map Ticket.room).toFinset=away piece 0 := by
    apply eq_of_subset_of_card_le
    · intro X m
      obtain ⟨r,q,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      obtain ⟨a,_,b⟩ := v _ q
      exact mem_filter.mpr ⟨a.winAt,b⟩
    rw [eight_windows,List.toFinset_card_of_nodup d,List.length_map,z]
  subst P V T
  rw [bank,← f,List.sum_toFinset _ d,List.map_map,estimate,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun r i => congrArg t
    (print_local (v r i).1 (v r i).2.1 M))

end Radial
end Hex.Honey
