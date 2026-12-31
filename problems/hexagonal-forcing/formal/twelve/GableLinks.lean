import GablePlace
import TrioLink
import TrioWing

/-! Read a three-way gate and its three neighbouring regions. Preserve the actual numbers of both ends of a pendant edge. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Gable
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {k c m v : ℕ}
  {N : List ℕ} {K : Ledger} {s : Strip} {A : Finset Pt} {Z : Stock}

theorem contact3 (P : Numbering D N) (h : stack K=actualBook P)
    (q : P.idx r=c) (e : P.idx i=m) (f : P.idx j=v) (a : s ∈ K) (b : s.length=3)
    (x : c ∈ s.map Prod.fst) (y : m ∈ s.map Prod.fst) (z : (v,1) ∈ s) :
    ∃ t, D.numRegion t=3 ∧ t ∈ D.joint r ∧ t ∈ D.joint i ∧ t ∈ D.joint j ∧ t ∈ D.zeroPorts j := by
  obtain ⟨t,_,o⟩ := from_strip P h a
  have d : D.numRegion t=3 := by rw [← record_length P,← o,stripKey,Multiset.coe_card,b]
  have l := (hit_iff P o r).mp (q.symm ▸ x)
  have i' := (hit_iff P o i).mp (e.symm ▸ y)
  have j' := (hit_iff P o j).mp (f.symm ▸ List.mem_map.mpr ⟨_,z,rfl⟩)
  have inJ : t ∈ D.joint j := D.at_joint.mpr ⟨D.at_area.mp j',by omega⟩
  have w : (v,1) ∈ record P t := by rw [← o,stripKey,Multiset.mem_coe];exact z
  obtain ⟨r₀,_,p⟩ := (record_mem P).mp w
  have u := P.inj ((congrArg Prod.fst p).trans f.symm)
  subst r₀
  have g : (D.debit j t).toNat=1 := congrArg Prod.snd p
  exact ⟨t,d,D.at_joint.mpr ⟨D.at_area.mp l,by omega⟩,
    D.at_joint.mpr ⟨D.at_area.mp i',by omega⟩,inJ,mem_filter.mpr ⟨inJ,by unfold debit at g;omega⟩⟩

theorem lone (w : (D.joint i).card=1) (x : t ∈ D.joint i) : D.joint i={t} := by
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr x)
  rw [w,card_singleton]

theorem attach (P : Numbering D N) (h : stack K=actualBook P)
    (q : P.idx i=c) (e : P.idx j=m) (a : s ∈ K) (b : s.length=2)
    (x : c ∈ s.map Prod.fst) (y : m ∈ s.map Prod.fst) (d : m≠c)
    (l : (D.joint j).card=1) : ∃ u, D.JoinAt i j u := by
  obtain ⟨u,_,p,r,w⟩ := Trio.edge_of P h q e a b x y
  exact ⟨u,⟨fun g => d (by rw [← e,g,q]),lone l r,p,w⟩⟩

theorem standard_end (a : Optimal D.A 10) (h : state D i=(10,1,0,6,0)) :
    D.StandardSix i := by
  obtain ⟨_,_,v,q,d⟩ := (state_iff a).mp h
  have w := D.fee_cast (by decide) a i
  unfold demand at v
  unfold gap at w
  have z : D.fee i=0 := by omega
  exact (D.standard_away (by decide) a z).resolve_left (fun t => by
    have := (D.atHub.mp t.1).1
    omega)

theorem tip_of {x : Frame} (a : Optimal D.A 10) (P : Numbering D x.1)
    (h : stack x.2=actualBook P) (e : P.idx i=m) (v : RowAt x m=(10,1,0,6,0)) :
    D.StandardSix i ∧ (D.joint i).card=1 := by
  have o := state_at (x:=x) P h a i
  rw [e,v] at o
  exact ⟨standard_end a o,((state_iff a).mp o).2.1⟩

theorem distinct (P : Numbering D N) (x : P.idx i=c) (y : P.idx j=m) (h : c≠m) :
    i≠j := fun t => h (x.symm.trans ((congrArg P.idx t).trans y))

theorem colors (a : Optimal D.A 10) (b : D.StandardHub i) (p : t ∈ D.joint i)
    (g : D.numRegion t=3) (x : D.JoinAt i j u) : D.hue t.val≠D.hue u.val := by
  have sep := D.separated (by decide : 2≤10) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨w,c,z⟩ := D.standard_pair sep b p
  have d : t≠u := fun e => by rw [e,x.count] at g;contradiction
  have e : u=w := mem_singleton.mp ((mem_insert.mp (z ▸ x.joint :
    u ∈ ({t,w} : Finset D.Gate))).resolve_left d.symm)
  rwa [e]

theorem usual (a : Optimal D.A 10) (h : state D i=(5,2,2,4,0)) (p : t ∈ D.joint i)
    (g : D.numRegion t=3) (x : D.JoinAt i j u) (e : D.StandardSix j) :
    Nonempty (D.NineArm t i) := by
  have b := Trio.standard_of a h
  exact ⟨⟨j,u,(D.at_joint.mp p).1,b.1,e,x,colors a b p g x⟩⟩

end Books.Gable
end Hex.Honey
