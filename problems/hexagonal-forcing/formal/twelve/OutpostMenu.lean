import OutpostTiles

/-! Small sets of forced occupied cells for the two types of terminals incident to the center. Only the implications of these finite covers are used. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
open Seat
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

def twins : Stock := [[(-2,2)],[(2,-3)],[(4,-2)],[(-2,4),(0,2)]]
def threes : Stock := [[(-1,-1)],[(0,3),(3,-3)],[(-4,5),(-2,3),(4,-2)],
  [(-3,3),(-2,2),(4,0)],[(-2,4),(0,4),(3,-2),(5,-4)]]

def apart (L M : List Pt) := L.all fun x => M.all (skip3 x)

def fence (L M : List Pt) (s : Seat) :=
  L.all fun p => if p=s.1 then true else M.all (skip3 p)

def beyond (B : List Pt) := B.filter fun p => decide (p ∉ basePair)

def hits (T : Stock) (L : List Pt) := T.any fun U => U.all fun x => decide (x ∈ L)

def bridge (v : Link) :=
  stubs.all fun U =>
    let L := U.map v.side.pose.map
    if fence L v.room v.side=true then hits twins (beyond v.room ++ L) else true

def fork (v : Triple) :=
  stubs.all fun U => stubs.all fun V =>
    let L := U.map v.west.pose.map
    let M := V.map v.east.pose.map
    if (fence L v.room v.west && fence M v.room v.east && apart L M)=true then
      hits threes (beyond v.room ++ L ++ M) else true

theorem two_ok : bridges.all bridge=true := by decide +kernel
theorem three_ok : tripods.all fork=true := by decide +kernel

variable {X Y : List Pt} {T : Stock} {R : Link} {S : Triple}

theorem hit_kept {P : Pt → Prop} (v : hits T X=true) (h : ∀ x ∈ X, P x) :
    ∃ V ∈ T, ∀ x ∈ V, P x := by
  obtain ⟨V,m,e⟩ := List.any_eq_true.mp v
  exact ⟨V,m,fun x w => h x (of_decide_eq_true (List.all_eq_true.mp e x w))⟩

theorem binary (d : R ∈ bridges) (h : X ∈ stubs)
    (w : fence (X.map R.side.pose.map) R.room R.side=true) :
    hits twins (beyond R.room ++ X.map R.side.pose.map)=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp two_ok R d) X h
  simp only [w,ite_true] at b
  exact b

theorem ternary (d : S ∈ tripods) (h : X ∈ stubs) (g : Y ∈ stubs)
    (w : fence (X.map S.west.pose.map) S.room S.west=true)
    (v : fence (Y.map S.east.pose.map) S.room S.east=true)
    (z : apart (X.map S.west.pose.map) (Y.map S.east.pose.map)=true) :
    hits threes (beyond S.room ++ X.map S.west.pose.map ++ Y.map S.east.pose.map)=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp three_ok S d) X h) Y g
  simp only [w,v,z,Bool.and_self,ite_true] at b
  exact b

end Grow.Outpost
end Hex.Honey
