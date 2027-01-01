import RadialSwap

/-! An ambiguous pair has a four-port central region. Regroup all side cuts according to the incident region, without choosing coordinates. -/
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
structure Core (D : World) (r : D.Area) (k : ℕ) : Prop where
  lo : 3≤k
  opt : Optimal D.A k
  four : D.FourRoot r

theorem has_core (l : 3≤k) (a : Optimal D.A k) (w : D.Dull) :
    ∃ r, Core D r k := by
  have v := w.enough a l
  obtain ⟨t,h⟩ := card_pos.mp (show 0<(D.forks 3).card by omega)
  obtain ⟨r,m,_⟩ := D.ternary_root l a h
  exact ⟨r,l,a,m,(D.center_type l a v m).trans (if_neg w.2),v⟩

theorem Core.data (p : Core D r k) : D.fee r=3 ∧ (k-3)%4=3 ∧
    D.massAt r=14 ∧ 1<Fintype.card D.Area ∧
    ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i := by
  obtain ⟨l,e,_,_,c,f,d,g,_⟩ :=
    D.double_profile trine_tables p.lo p.opt p.four.pos p.four.rank.ge
  have := p.four.size
  have := D.core_mass p.lo p.opt c
  exact ⟨f,by omega,by omega,by omega,g⟩

theorem Core.base (p : Core D r k) : D.fee r=(k-3)%4 := p.data.1.trans p.data.2.1.symm

theorem Core.thin (p : Core D r k) (j : i≠r) : D.fee i=0 := by
  have l := D.sum_fee p.lo p.opt
  rw [← add_sum_erase _ _ (mem_univ r)] at l
  have b := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨j,mem_univ i⟩)
  have := p.base
  omega

theorem Core.kind (p : Core D r k) (j : i≠r) :
    (i ∈ D.hubs ∧ (D.split.neighbors i).card=4 ∧ D.massAt i=13 ∧ D.demand i=2) ∨
    (i ∉ D.hubs ∧ (D.split.neighbors i).card=6 ∧ D.massAt i=22) := by
  have b := D.chamber_mass p.lo p.opt i
  have f := p.thin j
  rw [demand,← D.fee_cast p.lo p.opt] at b
  rcases p.data.2.2.2.2 i j with h|⟨q,w,_⟩
  · obtain ⟨q,w⟩ := D.atHub.mp h.1
    exact .inl ⟨h.1,q,by omega,by rw [demand,← D.fee_cast p.lo p.opt];omega⟩
  exact .inr ⟨fun h => by have := (D.atHub.mp h).1;omega,q,by omega⟩

noncomputable def line (D : World) (i : D.Area) :=
  (D.split.neighbors i).val.map fun t => D.breadth t i

noncomputable def book (D : World) := ∑ i, line D i

theorem line_size (D : World) (i : D.Area) :
    (line D i).card=(D.figures i).q := Multiset.card_map _ _

theorem book_count (l : 3≤k) (a : Optimal D.A k) (j : ℕ) :
    (book D).count j=(Shores.read D.A (j+2)).card := by
  have w : (book D).count j=∑ i, (line D i).count j := Multiset.count_sum
  rw [w,D.widths_read l a]
  let F (i : D.Area) (t : D.Gate) :=
    if t ∈ D.split.neighbors i then (if j=D.breadth t i then 1 else 0) else 0
  have atLine (i : D.Area) : (line D i).count j=∑ t, F i t := by
    have e : (line D i).count j=∑ t ∈ D.split.neighbors i, if j=D.breadth t i then 1 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,line,Multiset.count_map]
      rfl
    rw [e,← sum_subset (f:=F i) (subset_univ (D.split.neighbors i))
      (fun t _ h => if_neg h)]
    exact sum_congr rfl fun t m => (if_pos m).symm
  have atGate (t : D.Gate) : (D.widths t).count j=∑ i, F i t := by
    unfold F World.widths
    simp_rw [← D.at_area]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_filter,sum_const,
      nsmul_eq_mul,mul_one,Nat.cast_id,Multiset.count_map]
    rfl
  simp_rw [atLine,atGate]
  exact sum_comm

end Forests
end Hex.Honey
