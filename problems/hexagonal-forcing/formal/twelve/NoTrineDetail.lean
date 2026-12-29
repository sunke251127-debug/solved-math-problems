import PlainPins
import PlainTwin
import ForcedPole
import TernaryDetail

/-! In the absence of ternary terminals the single obstruction is the preserving mirror for orders 9, 17, 25, ... . The one-cell system remains possible. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r : ℕ} {b : Bool}

def PlainSigns (k r : ℕ) (b s : Bool) :=
  Detailed k r b s ∧ ¬(9≤k ∧ k%8=1 ∧ s=true)

theorem compulsory (hk : 9≤k) (a : Optimal A k) (e : k%8=1) (v : AxisSign false A) :
    HasTriple A := by
  obtain ⟨M,u⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,u⟩
  obtain ⟨p,_,m,c⟩ := exists_wheel (D:=D) (m:=true) (s:=false) v
  exact ⟨D,rfl,p.compelled (by omega) a e m c⟩

theorem binary_rigid (t : JunctionRule k v n q) (p : 0<v) :
    ∃ A, Optimal A k ∧ ShowsMode A 0 0 0 ∧ Detail A 1 false false := by
  have l : 9≤k ∧ (k%4=1 ∨ k%4=2) := by unfold JunctionRule at t;omega
  suffices ∃ A, Optimal A k ∧ ShowsMode A 0 0 0 ∧ Asymmetric A by
    obtain ⟨_,a,d,c⟩ := this
    exact ⟨_,a,d,unsigned ((asymmetric_iff (card_pos.mpr a.1.1)).mpr c)⟩
  rcases l.2 with h|h
  · have e : 5+4*((k-5)/4)=k := by omega
    exact e ▸ plain5 ((k-5)/4) (by omega)
  have e : 6+4*((k-6)/4)=k := by omega
  exact e ▸ plain6 ((k-6)/4) (by omega)

theorem plain_signs (hk : 1≤k) :
    (∃ A, Optimal A k ∧ ShowsMode A 0 0 0 ∧ Detail A r b s) ↔ PlainSigns k r b s := by
  constructor
  · rintro ⟨_,a,t,d⟩
    refine ⟨(detailed_spectrum hk).mp ⟨_,a,d⟩,?_⟩
    rintro ⟨l,e,w⟩
    exact (plain_iff hk a).mp t (compulsory l a e (d.2.mpr w))
  rintro ⟨u,h⟩
  obtain ⟨A,a,d⟩ := (detailed_spectrum hk).mpr u
  by_cases t : HasTriple A
  · obtain ⟨v,n,q,p,_,w⟩ := nontrivial_must hk a t d
    rcases w with ⟨rfl,rfl,rfl,z⟩|⟨rfl,rfl,z⟩|⟨rfl,rfl,rfl,z⟩
    · exact binary_rigid z p
    · have f : s=false ∧ 14≤k ∧ (k%8=2 ∨ k%8=6) := by
        rcases z.2 with ⟨_,_,l,r,_,y⟩|⟨_,_,l,r,y⟩|⟨_,_,l,r,y⟩
        · exact (h ⟨l,r,by cases s <;> first | rfl | contradiction⟩).elim
        · exact ⟨by cases s <;> first | rfl | contradiction,l,.inr r⟩
        exact ⟨by cases s <;> first | rfl | contradiction,by omega,.inl r⟩
      obtain ⟨rfl,l,q⟩ := f
      obtain ⟨_,a,t,c⟩ := (twins l q).2
      exact ⟨_,a,t,detail_single.mpr c⟩
    have f : 14≤k ∧ (k%8=2 ∨ k%8=6) := by
      rcases z.2 with ⟨_,_,_,_,y,_⟩|⟨_,_,l,r,_⟩|⟨_,_,l,r,_⟩
      · exact (Bool.false_ne_true y).elim
      · exact ⟨l,.inr r⟩
      exact ⟨by omega,.inl r⟩
    obtain ⟨_,a,t,c⟩ := (twins f.1 f.2).1
    exact ⟨_,a,t,unsigned ((half_only_iff (by omega) a).mpr c)⟩
  exact ⟨A,a,plain_of_absent hk a t,d⟩

end Ternary

end Hex.Honey
