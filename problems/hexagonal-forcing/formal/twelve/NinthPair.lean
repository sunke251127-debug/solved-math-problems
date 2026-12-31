import NinthArm

/-! The two-port exceptional region lies at an end of a five-region
path. The unique central six has two ordered, full-weight contacts. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace BentNine
variable {D} {m n : ℕ} (x : D.BentNine j t m)

theorem distinct (y : D.BentNine j u n) (b : D.Binary) (v : t≠u) :
    x.hub≠y.hub ∧ x.tip≠y.tip := by
  have h : x.hub≠y.hub := by
    intro w
    exact v (D.shared_gate y.diff (D.at_joint.mp y.inner).1 (D.at_joint.mp y.link).1
      (w ▸ (D.at_joint.mp x.inner).1) (D.at_joint.mp x.link).1)
  refine ⟨h,fun z => ?_⟩
  have s : y.post ∈ D.joint x.tip := z.symm ▸
    (show y.post ∈ D.joint y.tip by simp [y.edge.own])
  have m := D.at_area.mpr y.edge.parent
  have f := mem_singleton.mp (x.edge.own ▸ s : y.post ∈ ({x.post} : Finset D.Gate))
  rw [f,D.neighbours_of b (show x.post ∈ D.joint x.tip by simp [x.edge.own])
    x.edge.joint x.edge.sep,mem_insert,mem_singleton] at m
  exact h (m.resolve_left (fun e => x.away (e ▸ y.small))).symm

theorem short (q : (D.figures x.tip).q=n) : Nonempty (D.BentNine j t n) :=
  (x.leaf.symm.trans q) ▸ (show Nonempty (D.BentNine j t m) from ⟨x⟩)

end BentNine

def LongNine (j : D.Area) :=
  D.StandardSix j ∧ ∃ t u, t≠u ∧ Nonempty (D.BentNine j t 2) ∧ Nonempty (D.BentNine j u 6)

namespace NineMiddle
variable {D} (a : D.NineMiddle r j)
include a

theorem two_arms (w : (D.figures r).q=2) (p : t ∈ D.joint j) :
    ∃ m, Nonempty (D.BentNine j t m) := by
  obtain ⟨_,d,_,_,z⟩ := a.cases.resolve_right (fun h => by have := h.1;omega)
  obtain ⟨l,n,q⟩ := D.pair_regions p
  have b : l ∈ D.hubs := by
    rcases a.visible z p q n with f|f
    · subst l
      have e := D.joint_sum_two (by decide) a.best a.binary q p n
      have h := D.pair_value (by decide) a.best w (D.at_area.mpr (D.at_joint.mp q).1)
      have g := D.fee_cast (by decide) a.best r
      rw [a.fee,gap,w,d] at g
      rw [a.unit z a.central p] at e
      omega
    exact f
  obtain ⟨i,y,_⟩ := a.bent p q n b
  exact ⟨_,⟨y⟩⟩

theorem double_bend (w : (D.figures r).q=2) : D.LongNine j := by
  obtain ⟨_,_,c,_,z⟩ := a.cases.resolve_right (fun h => by have := h.1;omega)
  obtain ⟨t,u,ne,e⟩ := card_eq_two.mp a.degree
  obtain ⟨_,⟨x⟩⟩ := a.two_arms w (t:=t) (by simp [e])
  obtain ⟨_,⟨y⟩⟩ := a.two_arms w (t:=u) (by simp [e])
  obtain ⟨g,h⟩ := x.distinct y a.binary ne
  have op : x.tip≠y.hub := fun s => x.away (s.symm ▸ y.small)
  have po : y.tip≠x.hub := fun s => y.away (s.symm ▸ x.small)
  have v : ({x.tip,y.tip,x.hub,y.hub,j} : Finset D.Area)=univ := by
    apply eq_univ_of_card
    simp [c,h,x.edge.sep,x.apart,y.edge.sep,y.apart,x.diff,y.diff,g,op,po]
  have hs : r ∉ D.hubs := fun b => a.pos.ne' (D.atHub.mp b).2
  have q : r=x.tip ∨ r=y.tip := by
    have r' : r ∈ ({x.tip,y.tip,x.hub,y.hub,j} : Finset D.Area) := by rw [v];simp
    have j1 : r≠x.hub := fun l => hs (l.symm ▸ x.small)
    have j2 : r≠y.hub := fun l => hs (l.symm ▸ y.small)
    simpa [j1,j2,z.symm] using r'
  refine ⟨a.six z a.central,?_⟩
  rcases q with rfl|rfl
  · exact ⟨t,u,ne,x.short w,y.short (a.six h.symm y.away).1⟩
  exact ⟨u,t,ne.symm,y.short w,x.short (a.six h x.away).1⟩

end NineMiddle

end Hex.Honey.World
