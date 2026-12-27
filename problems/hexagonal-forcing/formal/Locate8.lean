import JointArms
import ForkTree
import Plans8

/-! Upper bound by choosing the unique exceptional region as the
first leaf. This argument is independent of the list of witnesses. -/
namespace Hex.Honey
open Finset Grow Grow.Plan8
open scoped Classical

namespace Grow.Plan8

def separated (p : Choice) :=
  Apart (left p.2.1).toFinset (right p.1 p.2.2).toFinset

def draw (p : Design) := diagram p.val

theorem locate {A P Q W : Finset Pt} {c b : Bool} (F : Chart c)
    (e : P=hubCells.toFinset.image F.f)
    (x : ∃ X ∈ sideJ8A, Q=X.toFinset.image F.f)
    (y : ∃ Y ∈ shorter b, W=Y.toFinset.image F.f)
    (d : Apart Q W) (u : A=P ∪ Q ∪ W) :
    ∃ p : Design, Plan8.separated p.val ∧ Congruent (draw p) A := by
  obtain ⟨X,m,rfl⟩ := x
  obtain ⟨Y,g,rfl⟩ := y
  obtain ⟨i,rfl⟩ := List.get_of_mem m
  obtain ⟨j,rfl⟩ := List.get_of_mem g
  let v : Choice := (b,i,j.cast (shorter_length b))
  have h : separated v := Apart.back F d
  refine ⟨⟨v,restrict v h⟩,h,c,F,?_⟩
  change A=(hubCells.toFinset ∪ (sideJ8A.get i).toFinset ∪
    ((shorter b).get j).toFinset).image F.f
  rw [u,e,image_union,image_union]

end Grow.Plan8

namespace World
variable (D : World)

theorem locate_joint8 (a : JointOptimal D.A 8) :
    ∃ p : Design, Plan8.separated p.val ∧ Congruent (draw p) D.A := by
  have hk : 3 ≤ 8 := by decide
  have p : 0<1 := by decide
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=1) a.1
  obtain ⟨s,C,_,_,d,_⟩ := D.one_root p a.1 g
  obtain ⟨_,h,⟨q,w,_,f⟩,_⟩ := (D.joint_extra p a.1 g).mp a
  obtain ⟨j,m⟩ := card_eq_one.mp h
  have hj : j ∈ D.hubs := by simp [m]
  have rj : r ≠ j := by
    rintro rfl
    have := (D.atHub.mp hj).1
    omega
  obtain ⟨i,v,ir⟩ := exists_mem_ne (s:=univ.erase j)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,C];decide) r
  have ij := (mem_erase.mp v).1
  have u : i ∉ D.hubs := by simp [m,ij]
  have si := s.six ir u
  have ci := (f i ir).2
  rw [if_neg u] at ci
  obtain ⟨t,y,x,z,o⟩ := D.fork_tree hk a.1 C hj rj ij ir.symm
  have ne : t ≠ y := by rintro rfl;exact o rfl
  obtain ⟨b,c,F,ch,l,lt,ly⟩ := D.hub_form hk a.1 hj x.parent z.parent o
  have h8 := D.joint_arm_eight (t:=t) hk a.1 g q d w (by simp [x.own])
  have h6 := D.joint_arm_six (t:=y) hk a.1 si ci (by simp [z.own])
  have leftWing := D.wing_filtered (D.trim_optimal hk a.1 t) x l lt h8 addJ8_checked sideJ8A_pass
  have rightWing (V : Stock) := D.wing_filtered (V:=V) (D.trim_optimal hk a.1 y) z l ly h6 addJ6_checked
  have apart := D.wings_apart j x.own z.own ne
  have size : 13+(D.clip r).card+22=H 8 := by
    rw [(D.optimal_eight hk a.1 g q d).2.2.2.2,formula,formula]
    decide
  have whole := D.whole_fork hk a.1 hj x z si.1 ne size
  rcases ch with rfl|rfl
  · exact locate (b:=false) F l leftWing (rightWing _ sideJ6B_pass) apart whole
  exact locate (b:=true) F l leftWing (rightWing _ sideJ6C_pass) apart whole

end World

theorem Grow.cover_joint8 {A : Finset Pt} (a : JointOptimal A 8) :
    ∃ p : Design, Plan8.separated p.val ∧ Congruent (draw p) A := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  exact D.locate_joint8 a

end Hex.Honey
