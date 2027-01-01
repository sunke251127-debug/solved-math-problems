import GroveAxis

/-! Rows at ordinary regions. Every five-cell region has exactly two shared ends. Its two other contacts have width zero. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
def unitWidth (j : ℕ) := 35*j-13
def times (j : ℕ) := 35*j
def shortRow (h j : ℕ) : Multiset ℕ :=
  unitWidth j ::ₘ (h-times j) ::ₘ 0 ::ₘ 0 ::ₘ 0

def node (C : Multiset ℕ) := C.sum+1
def tallRow (h : ℕ) (C : Multiset ℕ) : Multiset ℕ :=
  (h-unitWidth (node C)) ::ₘ C.map times

noncomputable def portsAt (D : World) (i : D.Area) (V : Finset D.Gate) :=
  V.val.map fun t => D.breadth t i

theorem ports_take {V : Finset D.Gate} (m : t ∈ V) :
    portsAt D i V=D.breadth t i ::ₘ portsAt D i (V.erase t) := by
  have n : t ∉ V.erase t := notMem_erase _ _
  have e := insert_val_of_notMem n
  rw [insert_erase m] at e
  rw [portsAt,e,Multiset.map_cons]
  rfl

theorem ports_two {V : Finset D.Gate} (c : V.card=2)
    (u : ∀ t ∈ V, D.breadth t i=0) : portsAt D i V=0 ::ₘ 0 ::ₘ 0 := by
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp c
  have a := u x (by simp)
  have b := u y (by simp)
  rw [portsAt,insert_val_of_notMem (show x ∉ ({y} : Finset D.Gate) by simp [n]),
    singleton_val,Multiset.map_cons,Multiset.map_singleton,a,b]
  rfl

theorem Core.short (p : Core D r k) (e : i≠r) (w : i ∈ D.hubs)
    (q : (D.split.neighbors i).card=4) (o : D.massAt i=13)
    (g : D.demand i=2) :
    ∃ j, 0<j ∧ times j<D.A.card ∧ line D i=shortRow D.A.card j := by
  obtain ⟨t,m,l,u⟩ := p.inward e
  have b := p.both m l
  have d := p.count_hub e w g
  obtain ⟨s,y⟩ := card_eq_one.mp (show ((D.joint i).erase t).card=1 by
    rw [card_erase_of_mem b,d])
  obtain ⟨n,sj⟩ := mem_erase.mp (show s ∈ (D.joint i).erase t by rw [y];simp)
  have sn := (D.at_joint.mp sj).1
  have a : t ∈ (D.split.neighbors i).erase s := mem_erase.mpr ⟨n.symm,m⟩
  have rest (v) (r : v ∈ ((D.split.neighbors i).erase s).erase t) : D.breadth v i=0 := by
    obtain ⟨vt,h⟩ := mem_erase.mp r
    obtain ⟨vs,vm⟩ := mem_erase.mp h
    apply p.private_zero vm
    intro g
    have z := mem_erase.mpr ⟨vt,g⟩
    rw [y,mem_singleton] at z
    exact vs z
  have total := D.breadth_row p.lo p.opt m
  rw [← add_sum_erase _ _ sn,← add_sum_erase _ _ a,sum_eq_zero rest] at total
  have pos : D.breadth s i≠0 := by
    intro no
    have := (D.breadth_range p.lo p.opt (D.at_area.mpr sn)).2.mp no
    have := (D.at_joint.mp sj).2
    omega
  have pos' : D.breadth t i≠0 := by
    intro no
    have := (D.breadth_range p.lo p.opt (D.at_area.mpr m)).2.mp no
    have := (D.at_joint.mp b).2
    omega
  have stamp := p.charge_out e sn (u s (mem_erase.mpr ⟨n,sn⟩)) pos
  rw [if_pos w] at stamp
  let j := (D.breadth s i+13)/35
  have step : D.breadth s i=35*j-13 ∧ 0<j := by
    unfold j
    omega
  refine ⟨j,step.2,by unfold times;omega,?_⟩
  have len : (((D.split.neighbors i).erase s).erase t).card=2 := by
    rw [card_erase_of_mem a,card_erase_of_mem sn,q]
  change portsAt D i (D.split.neighbors i)=_
  rw [ports_take sn,ports_take a,ports_two len rest,shortRow,unitWidth,times,step.1,
    show D.breadth t i=D.A.card-35*j by omega]

end Forests
end Hex.Honey
