import ForkRigidity
import Sextet

/-! A sharp upper bound on enclosed cells at minimum outer area.
The matching constructions for the converse are a separate question. -/
namespace Hex.Honey
open Finset
open scoped Classical

def innerLimit (k : ℕ) := (k-5)/4 + if k=10 ∨ k=12 then 1 else 0

theorem innerLimit_iff {j k : ℕ} :
    j ≤ innerLimit k ↔ j=0 ∨ 4*j+5 ≤ k ∨ j=2 ∧ (k=10 ∨ k=12) := by
  unfold innerLimit
  split <;> omega

theorem single_border {A : Finset Pt} (n : (outerLayer A).card=1) :
    (enclosed A A).card=0 := by
  by_contra g
  obtain ⟨p,h⟩ := card_pos.mp (Nat.pos_of_ne_zero g)
  obtain ⟨u,v⟩ := in_enclosed.mp h
  obtain ⟨x,a,m⟩ := exists_min_image A Prod.fst ⟨p,u⟩
  obtain ⟨y,b,l⟩ := exists_max_image A Prod.fst ⟨p,u⟩
  have min (z : Pt) : (z+dir 3).1=z.1+(-1) := rfl
  have max (z : Pt) : (z+dir 0).1=z.1+1 := rfl
  have r : x ∈ outerLayer A := by
    refine mem_filter.mpr ⟨a,fun f => ?_⟩
    have t := m _ (f 3)
    rw [min] at t
    omega
  have s : y ∈ outerLayer A := by
    refine mem_filter.mpr ⟨b,fun f => ?_⟩
    have t := l _ (f 0)
    rw [max] at t
    omega
  have := card_le_one.mp n.le _ r _ s
  subst y
  have f := m _ (v 3)
  have j := l _ (v 0)
  rw [min] at f
  rw [max] at j
  omega

namespace World
variable (D : World) {i : D.Area} {t : D.Gate} {k : ℕ}

theorem lone_opposite (m : t ∈ D.joint i) (d : (D.joint i).card=1)
    {c} (s : D.Separated) (h : c ≠ D.hue t.val) {u} (a : u ∈ D.ports c i) :
    D.Alone i u := by
  intro j b
  by_contra n
  obtain ⟨l,r⟩ := D.atPort.mp a
  let g : D.Gate := ⟨u,D.inTops.mpr (D.in_gate r)⟩
  have x : g ∈ D.joint i := by
    refine D.at_joint.mpr ⟨(D.near ..).mp l,?_⟩
    rw [← D.area_card]
    exact one_lt_card.mpr ⟨j,D.at_area.mpr ((D.near ..).mp b),
      i,D.at_area.mpr ((D.near ..).mp l),n⟩
  have y := card_le_one.mp d.le _ m _ x
  exact h ((D.side_eq s (D.gate t)).mp (y.symm ▸ (show g.val ∈ D.starts c from r))).symm

theorem even_leaf (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (m : t ∈ D.joint i) (d : (D.joint i).card=1)
    (p : ∀ c, 2*(D.ports c i).card=(D.figures i).q) : D.debit i t=0 := by
  have s := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  let c := !D.hue t.val
  have n : c ≠ D.hue t.val := by unfold c;cases D.hue t.val <;> decide
  have f : D.target i=((D.ports c i).card:ℤ) := by
    rw [D.target_eq s x y c]
    rw [sum_congr (g:=fun _ => (1:ℤ)) rfl
      (fun _ a => D.private_weight s a (D.lone_opposite m d s n a))]
    simp
  have r := p c
  have w := (D.leaf_cost hk l z d (by omega) m).1
  unfold demand gap at w
  omega

theorem outer_ceiling (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) : D.centres ≤ innerLimit k := by
  rw [innerLimit_iff]
  by_contra! neg
  have b : 0 < D.centres := by omega
  have u : k < 4*D.centres+5 := by omega
  obtain ⟨c,a,e⟩ := D.few_centres hk l z b u
  have w : D.centres=1 := by omega
  obtain ⟨_,n,f,list⟩ := (D.outer_estimate hk l z b).2 u
  have no (i) : i ∉ D.hubs := fun m => by
    have := card_pos.mpr ⟨_,m⟩
    omega
  have d (i) : (D.joint i).card=1 := by simpa [no i] using (a i).1
  obtain ⟨i⟩ := D.area_non (by omega) l
  obtain ⟨t,r⟩ := card_pos.mp (show 0 < (D.joint i).card by rw [d];decide)
  obtain ⟨j,m,p⟩ := e i t r
  have h : t ∈ D.joint j := D.at_joint.mpr ⟨D.at_area.mp m,(D.at_joint.mp r).2⟩
  have s := D.separated (by omega) l
  have half (c) : 2*(D.ports c j).card=(D.figures j).q := by
    rcases list j with ⟨y,r|r⟩|⟨r,_⟩
    · exact (no j (D.atHub.mpr ⟨r,y⟩)).elim
    · rw [D.six_split s (D.compact_area (by omega) l z j) r y,r]
    have a (v) : 0 < (D.ports v j).card := by
      obtain ⟨v',q,g⟩ := D.port_each v j
      exact card_pos.mpr ⟨_,D.atPort.mpr ⟨(D.near ..).mpr q,g⟩⟩
    have := D.ports_count s j c
    have := a c
    have := a (!c)
    omega
  have := D.even_leaf hk l z h (d j) half
  omega
end World

/-- Necessary part of the full inner-layer classification, on cell sets. -/
theorem inner_cap_bound {A : Finset Pt} {k : ℕ} (hk : 1 ≤ k)
    (h : Hexagonal A) (m : HasPerfect A) (e : forcing A=k)
    (w : (outerLayer A).card=H k) : (enclosed A A).card ≤ innerLimit k := by
  obtain ⟨M,t⟩ := m
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h,t⟩
  have b : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  have z : D.A.card=H k+D.centres := by change A.card=H k+(enclosed A A).card;omega
  have l : Lower (OrderStates D.le) k := e ▸ D.firm (witness_iff D.A)
  rcases (show k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl|rfl|a
  · rw [main_result.1] at w
    rw [single_border w]
    exact Nat.zero_le _
  · exact (D.outer_two_plain l z).le.trans (Nat.zero_le _)
  exact D.outer_ceiling a l z
end Hex.Honey
