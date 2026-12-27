import Coverage3
import ClipFlat

/-! The four possible bare cores at six ends. The matching test is
needed even when the clip itself has forcing number two. Alignment
witnesses come from Screen3Part0, with both poses of other3_0 kept. -/
namespace Hex.Honey.Grow
open Finset

def matchList : Stock := bests3 ++ [other3_0]

def MatchClipCase (B : List Pt) (U : List Seat) :=
  Hexagonal (Seat.model B U).toFinset → HasPerfect (Seat.model B U).toFinset →
  Within matchList (Seat.model B U).toFinset

def MatchTest (B : List Pt) :=
  ∃ L x y, Seat.check 6 B L x y=true ∧ MatchClipCase B (Lanes.lane 0 0 L) ∧
    MatchClipCase B (Lanes.lane 0 1 L) ∧ MatchClipCase B (Lanes.lane 1 0 L)

variable {B : List Pt} {U : List Seat}

theorem match_ok {i : ℕ} {L : List Pt} (e : matchList[i]?=some L)
    (g : Pose) (z : aligned L (Seat.model B U) g=true) : MatchClipCase B U :=
  fun _ _ => ⟨L,List.mem_of_getElem? e,aligned_congr z⟩

theorem match_bad (v : Seat.evenTest (Seat.model B U)=false) : MatchClipCase B U := by
  rintro h ⟨M,x⟩
  let D : World := ⟨(Seat.model B U).toFinset,M,flat_iff_holeFree.mpr h,x⟩
  have b : Balanced D.A := by
    refine colour_eq (E:=D.pairs) ?_ (fun _ m => D.single m)
    intro e a
    exact iff_of_true (edges_ends (D.edge_sub (D.inPairs.mp a))).1
      (edges_ends (D.edge_sub (D.inPairs.mp a))).2
  have := (Seat.even_iff _).mpr b
  simp [v] at this

theorem match_hall (X Y : List Pt)
    (v : hallTest (Seat.model B U) X Y=true) : MatchClipCase B U :=
  fun _ a => (hall_bad v a).elim

set_option maxHeartbeats 12000000 in
theorem matchScreen0 : MatchTest [(0,0),(0,1),(0,2),(0,3)] := by
  refine ⟨_,_,_,checked6_0,?_,?_,?_⟩
  · exact match_ok (i:=4) (L:=other3_0) rfl ⟨(4,-8),1,true⟩ (by decide +kernel)
  · exact match_ok (i:=4) (L:=other3_0) rfl ⟨(-4,-4),0,false⟩ (by decide +kernel)
  · exact match_ok (i:=0) (L:=best3_0) rfl ⟨(-4,-4),0,true⟩ (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem matchScreen1 : MatchTest [(0,0),(0,1),(0,2),(1,-1)] := by
  refine ⟨_,_,_,checked6_1,?_,?_,?_⟩
  · exact match_bad (by decide +kernel)
  · exact match_bad (by decide +kernel)
  · exact match_bad (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem matchScreen2 : MatchTest [(0,0),(0,1),(1,-2),(1,-1)] := by
  refine ⟨_,_,_,checked6_2,?_,?_,?_⟩
  · exact match_ok (i:=1) (L:=best3_1) rfl ⟨(-4,-6),0,false⟩ (by decide +kernel)
  · exact match_ok (i:=2) (L:=best3_2) rfl ⟨(-4,-6),0,false⟩ (by decide +kernel)
  · exact match_hall [(-3,2),(-3,3),(-2,1),(-2,2),(-2,3),(-1,1),(-1,2),(-1,3),(0,0),(0,1),(0,2),(0,3),(1,-1),(1,0),(1,1),(1,2),(2,-2),(2,-1),(2,0),(3,-2),(3,-1)] [(-3,2),(-3,3),(-3,4),(-2,2),(-2,3),(-1,1),(-1,2),(-1,3),(-1,4),(0,0),(0,1),(0,2),(0,3),(1,-1),(1,0),(1,1),(1,2),(2,-1),(2,0),(3,-1)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem matchScreen3 : MatchTest [(0,0),(1,-2),(1,-1),(2,-1)] := by
  refine ⟨_,_,_,checked6_3,?_,?_,?_⟩
  · exact match_ok (i:=3) (L:=best3_3) rfl ⟨(-4,-6),0,true⟩ (by decide +kernel)
  · exact match_bad (by decide +kernel)
  · exact match_bad (by decide +kernel)

theorem match_test : ∀ B ∈ pool4, MatchTest B := by
  intro B b
  simp only [pool4,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl|rfl
  · exact matchScreen0
  · exact matchScreen1
  · exact matchScreen2
  · exact matchScreen3

theorem match_six {D : World} {i : D.Area} (g : (D.sector i).Compact)
    (n : (D.figures i).q=6) (d : (D.figures i).D=0) :
    Within matchList (D.clip i) := by
  have b : (D.sector i).core.card=4 := by
    have h := ((D.sector i).neutral g d).2.2
    change (D.sector i).qnum=6 at n
    omega
  obtain ⟨B,a,c,F,e⟩ := sector _ level4 g d b
  obtain ⟨L,x,y,r,t,u,v⟩ := match_test B a
  have take {U} (m : (D.sector i).Assembly F U) (test : MatchClipCase B U) :
      Within matchList (D.clip i) := by
    have z : Congruent (Seat.model B U).toFinset (D.clip i) :=
      ⟨_,F,(D.sector i).cells_of_model F g e m⟩
    have a : Hexagonal (D.clip i) := flat_iff_holeFree.mp ((D.sector i).truncated_flat g)
    have p := D.clip_perfect g
    have h : Hexagonal (Seat.model B U).toFinset ∧ HasPerfect (Seat.model B U).toFinset := by
      obtain ⟨_,G,y⟩ := z.symm
      rw [y]
      exact ⟨G.hex a,G.perfect p⟩
    obtain ⟨X,h,q⟩ := test h.1 h.2
    exact ⟨_,h,q.trans z⟩
  exact ((D.sector i).arranged F g d e n r).2.elim (fun m => take m t)
    (fun b => b.elim (fun m => take m u) (fun m => take m v))

end Hex.Honey.Grow
