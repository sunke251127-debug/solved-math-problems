import MarkedClip

/-! Read possible ports from a cell set, even if the neighbouring region
is an internal node. The remaining cells have no other contact with the cap. -/
namespace Hex.Honey
open Finset

def ClearAt (B : List Pt) (s : Seat) : Prop :=
  (∀ y ∈ Seat.cap s, y ∈ B) ∧
  ∀ x ∈ B, x ∉ Seat.cap s → x ≠ s.1 → ∀ y ∈ Seat.cap s, ¬Adj x y

def SeatRoster (B : List Pt) (L : List Seat) : Prop :=
  ∀ p ∈ B, ∀ j : I, ClearAt B (p,j) → (p,j) ∈ L

theorem Chart.pull_pair {u v : Bool} (F : Chart u) (G : Chart v) :
    ∃ s : Seat, G.f 0=F.f s.1 ∧
      ({G.f (1,0),G.f (0,1)} : Finset Pt)=(Seat.cap s).toFinset.image F.f := by
  let H := F.inverse.comp G
  let s : Seat := (H.f 0,H.a 0)
  have go (p : Pt) : F.f (H.f p)=G.f p := F.redo _
  refine ⟨s,(go 0).symm,?_⟩
  have l : H.f 0+dir (H.d 0)=H.f (1,0) := H.move 0 0
  have r : H.f 0+dir (H.d 1)=H.f (0,1) := H.move 0 1
  rw [Seat.cap_set,image_insert,image_singleton]
  change _=({F.f (H.f 0+dir (H.a 0)),F.f (H.f 0+dir (H.a 0+1))} : Finset Pt)
  rcases H.angle 0 with ⟨a,b⟩|⟨a,b⟩
  · rw [a] at l
    rw [show H.d 1=H.a 0+1 from b] at r
    rw [l,r,go,go]
  rw [a] at l
  rw [show H.d 1=H.a 0 from b] at r
  rw [l,r,go,go,pair_comm]

namespace World
open Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable (D : World) {i : D.Area} {t : D.Gate} {c : Bool} {F : Chart c}
    {B : List Pt} {L : List Seat} {S : Stock}

theorem read_roster (h : (D.sector i).Compact) (e : B.toFinset.image F.f=D.clip i)
    (l : SeatRoster B L) (m : t ∈ D.split.neighbors i) :
    ∃ s ∈ L, D.Display i t F s := by
  obtain ⟨G,v⟩ := D.dock_exists h m
  obtain ⟨s,z,y⟩ := F.pull_pair G
  have w : (D.sector i).sight t=(Seat.cap s).toFinset.image F.f :=
    (v.two_cells h).symm.trans y
  have back {x : Pt} {U : Finset Pt} (a : F.f x ∈ U.image F.f) : x ∈ U := by
    obtain ⟨y,j,r⟩ := mem_image.mp a
    exact F.inj r ▸ j
  have pos : s.1 ∈ B := by
    have a : G.f 0 ∈ D.clip i := mem_union_left _ v.pos
    rw [z,← e] at a
    exact List.mem_toFinset.mp (back a)
  have cap (p) (b : p ∈ Seat.cap s) : F.f p ∈ (D.sector i).sight t := by
    rw [w]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr b)
  refine ⟨s,l _ pos s.2 ?_,?_,w⟩
  · constructor
    · intro p b
      have a := D.sight_in_clip m (cap p b)
      rw [← e] at a
      exact List.mem_toFinset.mp (back a)
    intro x a b c q d r
    have g : F.f x ∈ D.branchBody i t := by
      rw [branchBody,← e,w]
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (List.mem_toFinset.mpr a),
        fun k => b (List.mem_toFinset.mp (back k))⟩
    exact D.body_free h v _ (mem_sdiff.mpr ⟨g,fun z' =>
      c (F.inj ((mem_singleton.mp z').trans z))⟩) _
      (mem_filter.mp (cap q d)).1 (.inr (F.adj r))
  rw [← z]
  exact (D.sector i).tag_eq.mpr ⟨v.pos,v.tag⟩

theorem roster_branch (h : (D.sector i).Compact) (e : B.toFinset.image F.f=D.clip i)
    (l : SeatRoster B L)
    (x : ∀ s ∈ L, Posed S B.toFinset s.1 (Seat.cap s).toFinset)
    (m : t ∈ D.split.neighbors i) : D.BranchList i t S :=
  D.marked_branch h e x (D.read_roster h e l m)
end World

end Hex.Honey
