import AsterKind
import ShoreThree
import TrioVenue

/-! Read a binary leaf, the entry at its parent and the branch size from a numbered incidence row. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow
variable {D : World} {i j r l : D.Area} {t u v : D.Gate} {c w m n d : ℕ}
  {L : Ledger} {N : List ℕ} {s p : Strip} {S : Stock}

structure Leaf (s : Strip) (c w m : ℕ) : Prop where
  binary : s.length=2
  parent : (c,w) ∈ s
  tip : m ∈ s.map Prod.fst
  other : m≠c

instance : Decidable (Leaf s c w m) :=
  decidable_of_iff (s.length=2 ∧ (c,w) ∈ s ∧ m ∈ s.map Prod.fst ∧ m≠c)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.binary,h.parent,h.tip,h.other⟩⟩

theorem get_tip (P : Numbering D N) (a : Optimal D.A 10) (h : stack L=actualBook P)
    (e : P.idx j=c) (x : s ∈ L) (g : Leaf s c w m)
    (y : m<N.length) (k : degree m L=1) (z : ports (atSize N m)=n) :
    ∃ (i : D.Area) (t : D.Gate), stripKey s=record P t ∧
      D.JoinAt j i t ∧ (D.figures i).q=n ∧ (w=1 → t ∈ D.zeroPorts j) := by
  obtain ⟨i,f⟩ := P.full m y
  obtain ⟨t,_,o⟩ := from_strip P h x
  have b : D.numRegion t=2 := by rw [← record_length P,← o,stripKey,Multiset.coe_card,g.binary]
  have y := (hit_iff P o i).mp (f.symm ▸ g.tip)
  have z' := (hit_iff P o j).mp (e.symm ▸ List.mem_map.mpr ⟨_,g.parent,rfl⟩)
  have d : (D.joint i).card=1 := by rw [← degree_read P a h,f,k]
  have v : t ∈ D.joint i := D.at_joint.mpr ⟨D.at_area.mp y,by omega⟩
  have r : t ∈ D.joint j := D.at_joint.mpr ⟨D.at_area.mp z',by omega⟩
  have u : D.JoinAt j i t := ⟨fun h => g.other (by rw [← f,h,e]),
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr v) (by rw [d,card_singleton])).symm,r,b⟩
  refine ⟨i,t,o,u,?_,?_⟩
  · rw [← (labels D (by decide) a i).2.1,← P.cell i,f,z]
  intro w1
  have v : (c,w) ∈ record P t := by rw [← o,stripKey,Multiset.mem_coe]; exact g.parent
  obtain ⟨l,_,p⟩ := (record_mem P).mp v
  have f := P.inj ((congrArg Prod.fst p).trans e.symm)
  subst l
  have d : (D.debit j t).toNat=w := congrArg Prod.snd p
  exact mem_filter.mpr ⟨r,by unfold debit at d;omega⟩

theorem strip_ne (P : Numbering D N) (x : stripKey s=record P t) (y : stripKey p=record P u)
    (v : Entry) (h : v ∈ s) (k : v ∉ p) : t≠u := by
  intro e
  subst u
  have b : v ∈ stripKey s := Multiset.mem_coe.mpr h
  rw [x,← y] at b
  exact k (Multiset.mem_coe.mp b)

theorem six_face (a : Optimal D.A 10) (x : D.JoinAt j i t) (q : (D.figures i).q=6) :
    D.FaceSide j t add6 (D.wing j i t) :=
  D.leaf_side (D.trim_optimal (by decide) a t) x (six_leaf D (by decide) a x.own q) add6_checked

end Books.Trio
end Hex.Honey
