import ArmCapacity
import FullList

/-! Count the rows of a checked local list having two prescribed bits. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {i j : Fin m} {s t : Seat}

open Charge

namespace QuotientData
variable {T : QuotientData h n m d} {K : List Tag} {A B : Finset Pt}

def pairRows (K : List Tag) (i j : Fin m) (b c : Bool) :=
  K.filter fun t => (value m t.a i == b) && (value m t.a j == c)

theorem socket_value {u : Tag} {f : State} (a : T.Good) (p : T.Socket A i)
    (e : Same T.patch f (label T u)) (v : CapValue A b f) : value m u.a i=b := by
  let x := T.representative i
  obtain ⟨y,r⟩ := T.rep a i
  have z := v x ((p.mark _ y).mpr r)
  rw [e _ y] at z
  change value m u.a (T.block x)=b at z
  rwa [r] at z

theorem CenterTable.pair_count (z : T.CenterTable L R hop) (a : Accurate R K)
    (p : T.Socket A i) (q : T.Socket B j)
    (r : (pairRows K i j b c).length=k) :
    Ceiling L.toFinset (fun f => CapValue A b f ∧ CapValue B c f) k := by
  apply StateBound.of_patch (P:=T.patch) _ (T.toLayout.exact_cells z.layout)
    (T.toMesh.physical z.good.valid)
  refine ⟨(pairRows K i j b c).toFinset.image (label T),
    card_image_le.trans ((List.toFinset_card_le (l:=pairRows K i j b c)).trans r.le),?_⟩
  rintro f l ⟨x,y⟩
  obtain ⟨u,g,h⟩ := (a.lists z.good z.paths).onto f l
  have t : u ∈ (pairRows K i j b c).toFinset := by
    rw [List.mem_toFinset,pairRows,List.mem_filter,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    exact ⟨List.mem_toFinset.mp g,socket_value z.good p h x,socket_value z.good q h y⟩
  exact ⟨_,mem_image_of_mem _ t,fun v i => (h v i).symm⟩

theorem CenterTable.post_count (z : T.CenterTable L R hop) (a : Accurate R K)
    (p : T.Socket A i) (q : T.Socket B j)
    (r : (pairRows K i j b c).length=8) (u : (pairRows K i j b (!c)).length=2)
    (v : (pairRows K i j (!b) c).length=2) (w : (pairRows K i j (!b) (!c)).length=0) :
    PostCap L.toFinset A B b c :=
  ⟨z.pair_count a p q r,z.pair_count a p q u,z.pair_count a p q v,z.pair_count a p q w⟩

end QuotientData
end Hex.Honey
