import OutpostMenu

/-! A forbidden pattern consists of two ternary and two binary terminals. A marked option includes one visible cell and a few guaranteed cells beyond it. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
open Seat
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

def strokes (s : Seat) (X : List Pt) := lo s :: X.map s.pose.map

def marks (B : List Pt) (K : Stock) : Stock :=
  B.flatMap fun p => (List.finRange 6).flatMap fun j =>
    let s : Seat := (p,j)
    if ear3 B s=true then ((K.filter (past3 B s)).map (strokes s)) else []

def fits (P Q : Stock) : Bool :=
  P.any fun x => P.any fun y =>
    apart x y && Q.any fun z => (apart x z && apart y z) &&
      Q.any fun w => apart x w && apart y w && apart z w

def banned (B : List Pt) := fits (marks B threes) (marks B twins)=false

theorem mark_mem {s : Seat} {B X : List Pt} {K : Stock} (d : s.1 ∈ B)
    (h : ear3 B s=true) (n : X ∈ K) (q : past3 B s X=true) :
    strokes s X ∈ marks B K := by
  refine List.mem_flatMap.mpr ⟨_,d,List.mem_flatMap.mpr ⟨s.2,List.mem_finRange _,?_⟩⟩
  change strokes s X ∈ if ear3 B s=true then ((K.filter (past3 B s)).map (strokes s)) else []
  rw [if_pos h]
  exact List.mem_map.mpr ⟨X,List.mem_filter.mpr ⟨n,q⟩,rfl⟩

theorem fits_of {P Q : Stock} {x y z w : List Pt}
    (a : x ∈ P) (b : y ∈ P) (c : z ∈ Q) (d : w ∈ Q)
    (xy : apart x y=true) (xz : apart x z=true) (yz : apart y z=true)
    (xw : apart x w=true) (yw : apart y w=true) (zw : apart z w=true) :
    fits P Q=true := by
  refine List.any_eq_true.mpr ⟨x,a,List.any_eq_true.mpr ⟨y,b,Bool.and_eq_true_iff.mpr ⟨xy,?_⟩⟩⟩
  refine List.any_eq_true.mpr ⟨z,c,Bool.and_eq_true_iff.mpr ⟨by rw [xz,yz];rfl,?_⟩⟩
  exact List.any_eq_true.mpr ⟨w,d,by rw [xw,yw,zw];rfl⟩

end Grow.Outpost
end Hex.Honey
