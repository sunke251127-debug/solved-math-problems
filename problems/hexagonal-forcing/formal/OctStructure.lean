import EightLeaf
import TwoMarks
import Group8H

/-! At order eight there are three regions. A hub forces the exceptional
region to have eight ports. In the remaining case the middle region has
two prescribed zero-cost contacts. -/
namespace Hex.Honey.World
open Finset Grow Charge
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem order_eight (a : Optimal D.A 8) (g : D.gap r=1) :
    D.Rooted r ∧ Fintype.card D.Area=3 ∧ (D.figures r).D=0 ∧
    (((D.figures r).q=8 ∧ D.hubs.card=1) ∨
      ((D.figures r).q=6 ∧ D.hubs=∅ ∧ (D.zeroPorts r).card=2)) := by
  obtain ⟨s,C,_,w,d,f⟩ := D.one_root (n:=1) (by decide) a g
  obtain ⟨v,_,b⟩ := D.root_profile (n:=1) (by decide) a g
  have y : (D.hubs.erase r).card=D.hubs.card := by
    rw [erase_eq_of_notMem (by intro e;have := (D.atHub.mp e).1;omega)]
  exact ⟨s,C,d,by rw [← card_eq_zero];omega⟩

theorem eight_hub (a : Optimal D.A 8) (g : D.gap r=1) (q : (D.figures r).q=8) :
    Within octH D.A := by
  have hk : 3≤8 := by decide
  obtain ⟨s,C,d,y⟩ := D.order_eight a g
  obtain ⟨j,m⟩ := card_eq_one.mp (y.resolve_right (by rintro ⟨p,_⟩;omega)).2
  have hj : j ∈ D.hubs := by simp [m]
  have rj : r ≠ j := by
    rintro rfl
    have := (D.atHub.mp hj).1
    omega
  obtain ⟨i,v,ir⟩ := exists_mem_ne (s:=univ.erase j)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,C];decide) r
  have ij := (mem_erase.mp v).1
  have si := s.six ir (by simp [m,ij])
  obtain ⟨t,y,x,z,o⟩ := D.fork_tree hk a C hj rj ij ir.symm
  have ne : t ≠ y := by rintro rfl;exact o rfl
  obtain ⟨b,c,F,ch,l,lt,ly⟩ := D.hub_form hk a hj x.parent z.parent o
  have size : 13+(D.clip r).card+22=H 8 := by
    rw [(D.optimal_eight hk a g q d).2.2.2.2,formula,formula]
    decide
  exact D.fork_in_frame (D.trim_optimal hk a t) (D.trim_optimal hk a y) x z ne
    (D.whole_fork hk a hj x z si.1 ne size)
    (D.eight_leaf hk a g q d (by simp [x.own])) (six_leaf D hk a z.own si.1)
    addP8_checked add6_checked l lt ly (octH_joins b ch)

theorem triple_clip (a : Optimal D.A 8)
    (x : D.JoinAt j i t) (y : D.JoinAt j r u) (ne : t ≠ u)
    (q : (D.figures j).q=6) (b : (D.figures i).q=6) (d : (D.figures r).q=6) :
    D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u := by
  have hk : 3≤8 := by decide
  have ht := D.trim_optimal hk a t
  have hu := D.trim_optimal hk a u
  obtain ⟨sx,ex⟩ := D.wing_size ht x.count x.near x.parent
  obtain ⟨sy,ey⟩ := D.wing_size hu y.count y.near y.parent
  have h := (D.wings_apart j x.own y.own ne).disj
  have dx := D.wing_disjoint x.sep x.near x.parent
  have dy := D.wing_disjoint y.sep y.near y.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (D.clip_card (ht.small j)).1 sx) sy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,h⟩),
    card_union_of_disjoint dx,ex,ey,(D.clip_counts hk a j).2.2.2 q,(D.clip_counts hk a i).2.2.2 b,
    (D.clip_counts hk a r).2.2.2 d,a.2.2.2,formula]
  decide

open Frontier

theorem triple_cover (a : Optimal D.A 8) (g : D.gap j=1) (q : (D.figures j).q=6)
    {m : ℕ} {A : List Pt} {Z : Stock} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
    {B : List (Seat × Seat)} {G : List Pose} {f : V → Fin m} {pick : Fin m → Seat}
    (e : Congruent A.toFinset (D.clip j)) (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (screen : PairScreen A L P pick B G)
    (use : ∀ p ∈ B, JoinsAt Z A p.1 p.2 add6 add6) : Within Z D.A := by
  have hk : 3≤8 := by decide
  obtain ⟨s,C,d,p⟩ := D.order_eight a g
  obtain ⟨_,v,n⟩ := p.resolve_left (by rintro ⟨h,_⟩;omega)
  obtain ⟨t,ht,u,hu,ne⟩ := one_lt_card.mp (show 1<(D.zeroPorts j).card by omega)
  obtain ⟨i,r,x,y,_⟩ := D.join_two hk a C (mem_filter.mp ht).1 (mem_filter.mp hu).1 ne
  have b := (s.six x.sep (by simp [v])).1
  have c := (s.six y.sep (by simp [v])).1
  obtain ⟨_,F,y'⟩ := e
  exact D.middle_in_frame hk a (by unfold gap at g;omega) ht hu ne x y b c
    (D.triple_clip a x y ne q b c) y' id check loc screen use

end Hex.Honey.World
