import TrioCurve
import PathSites

/-! Read a binary connection from a numbered weighted tree and recover a two-contact hub. Both pins at that hub must have different colours. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {k c m v : ℕ}
  {N : List ℕ} {K : Ledger} {s : Strip}

theorem edge_of (P : Numbering D N) (h : stack K=actualBook P)
    (q : P.idx i=c) (e : P.idx j=m) (a : s ∈ K) (b : s.length=2)
    (x : c ∈ s.map Prod.fst) (y : m ∈ s.map Prod.fst) :
    ∃ t, stripKey s=record P t ∧ t ∈ D.joint i ∧ t ∈ D.joint j ∧ D.numRegion t=2 := by
  obtain ⟨t,_,o⟩ := from_strip P h a
  have d : D.numRegion t=2 := by rw [← record_length P,← o,stripKey,Multiset.coe_card,b]
  have l := (hit_iff P o i).mp (q.symm ▸ x)
  have r := (hit_iff P o j).mp (e.symm ▸ y)
  exact ⟨t,o,D.at_joint.mpr ⟨D.at_area.mp l,by omega⟩,
    D.at_joint.mpr ⟨D.at_area.mp r,by omega⟩,d⟩

theorem standard_of (a : Optimal D.A 10) (h : state D i=(5,c,2,4,0)) :
    D.StandardHub i := by
  obtain ⟨⟨q,d,w⟩,_⟩ := read_plate a h
  apply D.standard_connector (by decide) a (D.atHub.mpr ⟨q,d⟩)
  have := D.fee_cast (by decide) a i
  omega

theorem bend_of (a : Optimal D.A 10) (b : D.StandardHub i)
    (p : t ∈ D.joint j) (g : t ∈ D.joint i) (pair : D.numRegion t=2)
    (x : D.JoinAt i r u) (d : t≠u) (l : (D.figures r).q=v) (v₀ : v≠4)
    (h : i≠j) (o : r≠j) : Nonempty (D.BentNine j t v) := by
  have sep := D.separated (by decide : 2≤10) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨w,c,z⟩ := D.standard_pair sep b g
  have e : u=w := mem_singleton.mp ((mem_insert.mp (z ▸ x.joint :
    u ∈ ({t,w} : Finset D.Gate))).resolve_left d.symm)
  subst w
  have g₀ : r ∉ D.hubs := fun y => v₀ (l.symm.trans (D.atHub.mp y).1)
  exact ⟨i,r,u,p,g,b.1,x,g₀,l,o,h,c,z,pair⟩

end Books.Trio
end Hex.Honey
