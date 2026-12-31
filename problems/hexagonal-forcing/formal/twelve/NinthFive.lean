import NinthPair

/-! With a single hub, orient the two contacts by distance to the
leaf. The five-port area can be central or the shorter leaf. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

def MixedNine (j : D.Area) :=
  ∃ i t u, D.JoinAt j i t ∧ t≠u ∧ (Nonempty (D.BentNine j u 6) ∧
    (((D.figures j).q=5 ∧ D.target j=2 ∧ t ∈ D.zeroPorts j ∧ D.StandardSix i) ∨
      (D.StandardSix j ∧ (D.figures i).q=5)))

namespace NineMiddle
variable {D} (a : D.NineMiddle r j)
include a

theorem one_side (w : (D.figures r).q=5)
    (n : i≠j) (m : h≠j) (e : i≠h)
    (p : t ∈ D.joint j) (q : t ∈ D.joint i) (x : u ∈ D.joint j) (y : u ∈ D.joint h)
    (d : D.joint j={t,u}) (ne : t≠u) :
    (i ∉ D.hubs ∧ h ∈ D.hubs) ∨ (h ∉ D.hubs ∧ i ∈ D.hubs) := by
  obtain ⟨_,z,_,b⟩ := a.cases.resolve_left (fun v => by have := v.1;omega)
  by_cases l : i ∈ D.hubs
  · right
    refine ⟨fun g => e ?_,l⟩
    obtain ⟨s,c⟩ := card_eq_one.mp b
    rw [c,mem_singleton] at l g
    exact l.trans g.symm
  left
  refine ⟨l,?_⟩
  by_contra v
  by_cases s : j=r
  · subst j
    have u := D.joint_sum_two (by decide) a.best a.binary q p n
    have g := D.joint_sum_two (by decide) a.best a.binary y x m
    have o := D.joint_cost_two (by decide) a.best d ne
    rw [a.unit n l q] at u
    rw [a.unit m v y] at g
    rw [demand,← D.fee_cast (by decide) a.best r,a.fee,w,z] at o
    omega
  exact e (((a.visible s p q n).resolve_right l).trans
    ((a.visible s x y m).resolve_right v).symm)

theorem orient (w : (D.figures r).q=5) (n : i≠j) (m : h≠j)
    (p : t ∈ D.joint j) (q : t ∈ D.joint i) (x : u ∈ D.joint j) (y : u ∈ D.joint h)
    (ne : t≠u) (l : i ∉ D.hubs) (b : h ∈ D.hubs) : D.MixedNine j := by
  obtain ⟨_,z,_,_⟩ := a.bent x y m b
  have e := a.edge p q n l
  have d : z.tip≠i := by
    intro v
    have c : z.post ∈ D.joint i := v ▸ (show z.post ∈ D.joint z.tip by simp [z.edge.own])
    rw [e.own,mem_singleton] at c
    have h' := D.at_area.mpr z.edge.parent
    rw [c,D.neighbours_of a.binary q p n,mem_insert,mem_singleton] at h'
    exact z.diff (h'.resolve_left (fun eq => l (eq ▸ z.small)))
  refine ⟨i,t,u,e,ne,?_⟩
  by_cases jr : j=r
  · subst j
    have v := D.joint_sum_two (by decide) a.best a.binary q p n
    rw [a.unit n l q] at v
    have o := D.fee_cast (by decide) a.best r
    have y := a.cases.resolve_left (fun t => by have := t.1;omega)
    rw [gap,a.fee,w,y.2.1] at o
    exact ⟨z.short (a.six z.apart z.away).1,
      .inl ⟨w,by omega,mem_filter.mpr ⟨p,by omega⟩,a.six n l⟩⟩
  obtain rfl := (a.visible jr p q n).resolve_right l
  exact ⟨z.short (a.six d z.away).1,.inr ⟨a.six jr a.central,w⟩⟩

theorem single_bend (w : (D.figures r).q=5) : D.MixedNine j := by
  obtain ⟨t,u,ne,d⟩ := card_eq_two.mp a.degree
  have p : t ∈ D.joint j := by simp [d]
  have x : u ∈ D.joint j := by simp [d]
  obtain ⟨i,n,q⟩ := D.pair_regions p
  obtain ⟨h,m,y⟩ := D.pair_regions x
  have g : i≠h := by
    rintro rfl
    exact ne (D.shared_gate n (D.at_joint.mp y).1 (D.at_joint.mp x).1
      (D.at_joint.mp q).1 (D.at_joint.mp p).1)
  rcases a.one_side w n m g p q x y d ne with ⟨l,b⟩|⟨l,b⟩
  · exact a.orient w n m p q x y ne l b
  exact a.orient w m n x y p q ne.symm l b

end NineMiddle

theorem ninth_binary (a : Optimal D.A 9) (d : D.forks 3=∅) :
    (∃ j i r t u, D.NineFlat j i r t u) ∨
    (∃ j, D.LongNine j) ∨ (∃ j, D.MixedNine j) := by
  by_cases h : ∀ i, (D.figures i).D=0
  · exact .inl (D.ninth_flat a d h)
  push Not at h
  obtain ⟨r,z⟩ := h
  obtain ⟨j,p⟩ := D.ninth_positive a d (Nat.pos_of_ne_zero z)
  rcases p.cases with w|w
  · exact .inr (.inl ⟨j,p.double_bend w.1⟩)
  exact .inr (.inr ⟨j,p.single_bend w.1⟩)

end Hex.Honey.World
