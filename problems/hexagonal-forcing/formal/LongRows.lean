import ArmRows
import PostRows
import LongCapacity

namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {i j : Fin m} {s t : Seat}

variable {K : List (CountRow m)}

namespace QuotientData
variable (T : QuotientData h n m d)

theorem long_checked (i : Fin m) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (K : List (CountRow m)) (L : List Pt) (p : Pt)
    (points : T.toLayout.lists L)
    (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (list : same L (S++X)=true) (mem : p ∈ S) (ix : T.block (corner p 0)=i)
    (w : R.countTest K=true) (q : massCheck R K i true (29*2^k)=true)
    (u : massCheck R K i false (7*2^k)=true) :
    LongCap S.toFinset X.toFinset true k := by
  have r := same_iff.mp list
  rw [List.toFinset_append] at r
  have eq := T.toLayout.exact_cells points
  rw [r] at eq
  have z : corner p 0 ∈ verts S.toFinset :=
    mem_verts.mpr ⟨p,List.mem_toFinset.mpr mem,mem_corners.mpr ⟨0,rfl⟩⟩
  exact ⟨T.cap_bound a law arcs eq z subset_union_left ix w q,
    T.cap_bound a law arcs eq z subset_union_left ix w u⟩

end QuotientData

open Charge
namespace QuotientData
variable {T : QuotientData h n m d} {K : List Tag} {A B : Finset Pt}

theorem CenterTable.base_count (z : T.CenterTable L R hop) (a : Accurate R K)
    (p : T.Socket A i) (q : T.Socket B j)
    (r : (pairRows K i j b c).length=6*2^k) (u : (pairRows K i j b (!c)).length=2^k)
    (v : (pairRows K i j (!b) c).length=2^k) (w : (pairRows K i j (!b) (!c)).length=0) :
    BaseCap L.toFinset A B b c k :=
  ⟨z.pair_count a p q r,z.pair_count a p q u,z.pair_count a p q v,z.pair_count a p q w⟩

end QuotientData
end Hex.Honey
