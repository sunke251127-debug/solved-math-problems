import RadialGarden
import SurfTables
import SurfLookup

/-! Compress each verified flood fill to its size and membership bits at the marked cells. Evaluate the compressed record at arbitrary loads. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

abbrev Strip := ℕ × List Bool
abbrev Stencil := List Strip

def tap : List Bool → List ℕ → ℕ
  | b::B, v::V => (if b then v else 0) + tap B V
  | _,_ => 0

def stamp (P : List Pt) (b : Cut) : Strip :=
  (b.2.length,P.map (fun p => decide (p ∈ b.2)))

def printOf (P : List Pt) (r : Ticket) : Stencil := r.blocks.map (stamp P)

def totalAt (V : List ℕ) (s : Strip) := s.1 + tap s.2 V

def readAt (V : List ℕ) (t : Gauge) (s : Stencil) : ℕ :=
  t ↑(s.map (totalAt V))

def estimate (V : List ℕ) (t : Gauge) (T : List Stencil) :=
  (T.map (readAt V t)).sum

theorem tap_charge (L : List Pt) (M : Loads) :
    tap ((M.map Prod.fst).map (fun p => decide (p ∈ L))) (M.map Prod.snd) =
      charge L.toFinset M := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    rcases b with ⟨p,n⟩
    simp [tap,charge,← ih,Function.comp_def]

theorem stamp_true {r : Ticket} {b : Cut} (v : r.Valid A)
    (a : Good A) (m : b ∈ r.blocks) (M : Loads) :
    totalAt (M.map Prod.snd) (stamp (M.map Prod.fst) b) =
      (basin A r.room b.1).card + charge (basin A r.room b.1) M := by
  obtain ⟨x,j⟩ := (a.connected v.winAt).1
  obtain ⟨u,z⟩ := v.2.2.2.2.2 b m
  have h : b.1 ∈ spots A r.room := by
    rw [v.2.2.2.2.1,List.mem_toFinset]
    exact List.mem_map_of_mem m
  rw [a.basin v.winAt h j,u.full (z j),List.toFinset_card_of_nodup u.1]
  exact congrArg (b.2.length + ·) (tap_charge b.2 M)

theorem print_true {r : Ticket} (v : r.Valid A) (a : Good A) (M : Loads) :
    panel A r.room M =
      ↑((printOf (M.map Prod.fst) r).map (totalAt (M.map Prod.snd))) := by
  have hx : r.pins.toFinset.val=↑r.pins := by
    change (↑r.pins.dedup : Multiset Pt)=_
    rw [List.dedup_eq_self.mpr v.2.2.2.1]
  rw [panel,v.2.2.2.2.1,hx]
  simp only [Ticket.pins,Multiset.map_coe,printOf,List.map_map]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  exact List.map_congr_left fun _ i => (stamp_true v a i M).symm

theorem stencil_true {Z : List Ticket} {T : List Stencil} (f : FullMap A k Z)
    {P : List Pt} (h : Z.map (printOf P)=T) {M : Loads} {V : List ℕ}
    (p : M.map Prod.fst=P) (e : M.map Prod.snd=V) (t : Gauge) :
    value A M t=estimate V t T := by
  subst P V T
  rw [value,← f.exact,drawn,List.sum_toFinset _ f.unique,List.map_map,estimate,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun r i => congrArg t
    (print_true (f.checked r i) ⟨k,f.low,f.opt⟩ M))

end Radial
end Hex.Honey
