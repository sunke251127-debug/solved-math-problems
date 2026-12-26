import LayerArea
import LayerEnd

namespace Hex
open Finset
open scoped Classical
namespace Certificate
variable {C V T : Type} [DecidableEq C] [DecidableEq V] [Fintype C] [Fintype T]
    {r : V → V → Prop}
variable (P : Certificate C V T r) [Nonempty C] {k : ℕ}

theorem plus_slack (lo : Lower (OrderStates r) k) :
    70*k + 31*(Fintype.card T-2*k) + 8*P.surplus + (∑ i, P.slack i) ≤ 8*P.area+34 := by
  have hi := P.interfaces
  have inc := P.interfaces
  simp_rw [P.ports] at inc
  rw [sum_add_distrib,P.ends] at inc
  obtain ⟨a,b⟩ := P.W.switch_bound k lo inc
  rw [← P.ends] at a b
  have := P.accounting
  have := P.slack_total
  omega

end Certificate

namespace Honey
namespace World
variable (D : World)

theorem in_dark {p : Pt} {i : D.Area} (l : p ∈ i.val) (h : Wrapped D.A p) :
    p ∈ (D.sector i).dark := by
  refine in_enclosed.mpr ⟨l,fun u => ?_⟩
  have a := h u
  rw [← D.full] at a
  rcases mem_union.mp a with b|b
  · obtain ⟨j,m⟩ := zone_here b
    have e : i=j := (regions D.rest).unique_adj l m ⟨u,rfl⟩
    subst j
    exact mem_union_left _ m
  · exact mem_union_right _ b

theorem enclosed_count :
    (Honey.enclosed D.A D.A).card ≤
      (∑ i, (D.sector i).dark.card) +
      (∑ t : D.Gate, (Honey.enclosed D.A (D.room t.val)).card) := by
  have s : Honey.enclosed D.A D.A ⊆
      univ.biUnion (fun i => (D.sector i).dark) ∪
      univ.biUnion (fun t : D.Gate => Honey.enclosed D.A (D.room t.val)) := by
    intro p m
    obtain ⟨a,h⟩ := in_enclosed.mp m
    rw [← D.full] at a
    rcases mem_union.mp a with b|b
    · obtain ⟨i,l⟩ := zone_here b
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,D.in_dark l h⟩)
    obtain ⟨t,l⟩ := D.terminals.at_all.mp b
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_univ _,in_enclosed.mpr ⟨l,h⟩⟩)
  exact (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))

theorem bill (i : D.Area) :
    4+2*(D.sector i).dark.card ≤ (D.figures i).q+(D.figures i).D ∧
    2*(D.sector i).dark.card ≤ (D.figures i).D := by
  let Q := D.sector i
  have m : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  have u : Q.dark.card ≤ Q.A.card := card_le_card (enclosed_sub ..)
  have b := Q.area
  have t : Q.data.D=0 → Q.y=0 ∧ Q.x=Q.qnum ∧ 2*Q.z+10=3*Q.qnum := Q.data.budget.2
  change 4+2*Q.dark.card ≤ Q.qnum+Q.data.D ∧ 2*Q.dark.card ≤ Q.data.D
  by_cases h : Q.dark.Nonempty
  · have := Q.dark_cost h
    omega
  rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)]
  omega

theorem outer_two (lo : Lower (OrderStates D.le) 2) :
    13 + (Honey.enclosed D.A D.A).card ≤ D.A.card := by
  have e := D.enclosed_count
  have g := D.gates_lower (by decide : 2 ≤ 2) lo
  have a (t : D.Gate) : (D.costs t).d+(D.costs t).r+
      (Honey.enclosed D.A (D.room t.val)).card ≤ (D.costs t).b := D.terminal_extra t
  have b := sum_le_sum (s:=univ) (fun t _ => a t)
  rw [sum_add_distrib,sum_add_distrib,D.all_contacts,D.all_links] at b
  have u := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => (D.bill i).1)
  have v := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => (D.bill i).2)
  have z := sum_congr (s₁:=(univ : Finset D.Area)) rfl (fun i _ => (D.figures i).budget_eq)
  have s := D.tiles
  have h := D.total_ends
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b u v z s
  omega

theorem outer_stability {k : ℕ} (n : 3 ≤ k) (lo : Lower (OrderStates D.le) k) :
    70*k + 31*(Fintype.card D.Gate-2*k) + 8*(Honey.enclosed D.A D.A).card ≤
    8*D.A.card+34 := by
  have r : 2 ≤ k := by omega
  letI := D.area_non r lo
  have s := D.separated r lo
  have h : 4 < Fintype.card D.Gate := by have := D.gates_lower r lo;omega
  let P := D.certificate s h
  have w (i : D.Area) : 8*(D.sector i).dark.card ≤ P.slack i := by
    by_cases a : (D.sector i).dark.Nonempty
    · have b : 8*(D.sector i).dark.card+6 ≤ (P.cells i).q+4*(P.cells i).D :=
        (D.sector i).dark_positive a
      have := P.slack_exact i
      omega
    simp [not_nonempty_iff_eq_empty.mp a]
  have u (t : D.Gate) : (Honey.enclosed D.A (D.room t.val)).card ≤
      (P.caps t).b-((P.caps t).d+(P.caps t).r) := by
    change _ ≤ (D.room t.val).card-(D.numContact t+D.numRegion t)
    have := D.terminal_extra t
    omega
  have v := sum_le_sum (s:=univ) (fun t _ => u t)
  change _ ≤ P.surplus at v
  have f := sum_le_sum (s:=univ) (fun i _ => w i)
  rw [← mul_sum] at f
  have a := P.plus_slack lo
  have z : P.area=D.A.card := D.explicit_area s h
  have := D.enclosed_count
  omega

theorem outer :
    H (forcing D.A)+(Honey.enclosed D.A D.A).card ≤ D.A.card := by
  have a := D.positive (witness_iff D.A)
  have l := D.firm (witness_iff D.A)
  rw [formula]
  by_cases n : 3 ≤ forcing D.A
  · have := D.outer_stability n l
    have := ceil_formula n
    omega
  rcases (show forcing D.A=1 ∨ forcing D.A=2 by omega) with b|b
  · rw [b]
    change 1+(Honey.enclosed D.A D.A).card ≤ D.A.card
    have := enclosed_not_all D.flat.non
    omega
  · rw [b] at l ⊢
    exact D.outer_two l

end World

def outerLayer (A : Finset Pt) := A.filter (fun p => ¬Wrapped A p)

/-- The full threshold also bounds just the cells adjacent to the exterior. -/
theorem outer_bound {A : Finset Pt} (h : Hexagonal A) (m : HasPerfect A) :
    H (forcing A) ≤ (outerLayer A).card := by
  obtain ⟨M,t⟩ := m
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h,t⟩
  have b : H (forcing A)+(enclosed A A).card ≤ A.card := D.outer
  have a : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  omega

theorem all_outer {A : Finset Pt} (h : Hexagonal A) (m : HasPerfect A)
    (w : A.card=H (forcing A)) :
    ∀ p ∈ A, ∃ i : I, p+dir i ∉ A := by
  have b : A ⊆ outerLayer A :=
    (eq_of_subset_of_card_le (filter_subset ..) (w.le.trans (outer_bound h m))).symm.subset
  intro p a
  by_contra! n
  exact (mem_filter.mp (b a)).2 n

end Honey
end Hex
