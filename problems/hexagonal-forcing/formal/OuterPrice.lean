import OuterLayer
import BuriedGap
import Rare

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ}

noncomputable abbrev innerArea (i : D.Area) := (D.sector i).dark.card
noncomputable abbrev innerEnd (t : D.Gate) := (Honey.enclosed D.A (D.room t.val)).card
noncomputable abbrev capSum (t : D.Gate) :=
  (D.costs t).b-((D.costs t).d+(D.costs t).r)

theorem inner_cap (t : D.Gate) : D.innerEnd t ≤ D.capSum t := by
  have h : D.numContact t+D.numRegion t+D.innerEnd t ≤ (D.room t.val).card := D.terminal_extra t
  change _ ≤ (D.room t.val).card-(D.numContact t+D.numRegion t)
  omega

theorem outer_small (lo : Lower (OrderStates D.le) 2)
    (z : D.A.card=13+(Honey.enclosed D.A D.A).card) :
    Fintype.card D.Area=1 ∧
    (∑ t, D.capSum t) ≤ ∑ t, D.innerEnd t ∧
    (∑ i, ((D.figures i).q+4*(D.figures i).D)) ≤ 4+8*∑ i, D.innerArea i := by
  have e : (Honey.enclosed D.A D.A).card ≤
      (∑ i, D.innerArea i)+(∑ t, D.innerEnd t) := D.enclosed_count
  have g := D.gates_lower (by decide : 2 ≤ 2) lo
  have a (t : D.Gate) :
      (D.costs t).b=(D.costs t).d+(D.costs t).r+D.capSum t :=
    (Nat.add_sub_of_le (terminal_bound (D.costs t))).symm
  have b := sum_congr (s₁:=univ) rfl (fun t _ => a t)
  rw [sum_add_distrib,sum_add_distrib,D.all_contacts,D.all_links] at b
  have p : (∑ t, D.innerEnd t) ≤ ∑ t, D.capSum t := by
    apply sum_le_sum
    intro t _
    exact D.inner_cap t
  have u (i : D.Area) : 4+2*D.innerArea i ≤ (D.figures i).q+(D.figures i).D := (D.bill i).1
  have v (i : D.Area) : 2*D.innerArea i ≤ (D.figures i).D := (D.bill i).2
  have w := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => u i)
  have x := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => v i)
  have y := sum_congr (s₁:=(univ : Finset D.Area)) rfl (fun i _ => (D.figures i).budget_eq)
  have s := D.tiles
  have h := D.total_ends
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b w x y s ⊢
  omega

theorem outer_price (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card) :
    (∑ t, D.capSum t) ≤ ∑ t, D.innerEnd t ∧
    ∀ i, (D.figures i).q+4*(D.figures i).D ≤ 12+8*D.innerArea i := by
  rw [formula] at z
  by_cases a : 3 ≤ k
  · letI := D.area_non hk l
    have s := D.separated hk l
    have h : 4 < Fintype.card D.Gate := by have := D.gates_lower hk l;omega
    let P := D.certificate s h
    let f (i : D.Area) := P.slack i - 8*D.innerArea i
    have fee (i : D.Area) : P.slack i=8*D.innerArea i+f i := by
      apply (Nat.add_sub_of_le _).symm
      by_cases g : (D.sector i).dark.Nonempty
      · have b : 8*D.innerArea i+6 ≤ (P.cells i).q+4*(P.cells i).D :=
          (D.sector i).dark_positive g
        have := P.slack_exact i
        omega
      simp [innerArea,not_nonempty_iff_eq_empty.mp g]
    have u (t : D.Gate) : D.innerEnd t ≤ D.capSum t :=
      D.inner_cap t
    have v := sum_le_sum (s:=univ) (fun t _ => u t)
    have w := sum_congr (s₁:=univ) rfl (fun i _ => fee i)
    rw [sum_add_distrib,← mul_sum] at w
    have e : (Honey.enclosed D.A D.A).card ≤
        (∑ i, D.innerArea i)+(∑ t, D.innerEnd t) := D.enclosed_count
    have x := P.plus_slack l
    rw [w] at x
    have q : P.area=D.A.card := D.explicit_area s h
    have j : P.surplus=∑ t,D.capSum t := rfl
    have := ceil_formula a
    refine ⟨by omega,fun i => ?_⟩
    have m : f i ≤ ∑ j, f j := single_le_sum (fun j _ => Nat.zero_le (f j)) (mem_univ i)
    have := fee i
    have := P.slack_exact i
    change (P.cells i).q+4*(P.cells i).D ≤ _
    omega
  obtain rfl : k=2 := by omega
  obtain ⟨c,x,y⟩ := D.outer_small l z
  refine ⟨x,fun i => ?_⟩
  let f (j : D.Area) := (D.figures j).q+4*(D.figures j).D
  have b : ∑ j,f j=f i := by
    have u : (univ : Finset D.Area) = {i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_univ _)) (by rw [card_univ,card_singleton,c])).symm
    rw [u,sum_singleton]
  have r : (∑ j,D.innerArea j)=D.innerArea i := by
    have u : (univ : Finset D.Area) = {i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_univ _)) (by rw [card_univ,card_singleton,c])).symm
    rw [u,sum_singleton]
  change (∑ j, f j) ≤ _ at y
  rw [b,r] at y
  change f i ≤ _
  omega

theorem outer_region (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card) (i : D.Area) :
    D.innerArea i=0 ∧ (D.figures i).listed ∧
    (D.figures i).q+4*(D.figures i).D ≤ 12 := by
  have v := (D.outer_price hk l z).2 i
  have b : D.innerArea i=0 := by
    by_contra n
    have t : 2*D.innerArea i+3 ≤ (D.figures i).D :=
      (D.sector i).dark_gap (card_pos.mp (Nat.pos_of_ne_zero n))
    obtain ⟨p,m,_⟩ := D.port_each true i
    have : 0 < (D.figures i).q := card_pos.mpr ⟨p,m⟩
    omega
  rw [b,mul_zero,add_zero] at v
  exact ⟨b,(D.figures i).classify ((D.sector i).contact_total v) v
    (D.no_triangle (D.separated hk l) i v),v⟩

theorem outer_short (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card) (i : D.Area) (t : D.Gate) :
    lengthT i.val (D.room t.val) = if 0 < segs i.val (D.room t.val) then 1 else 0 := by
  have m : lengthT i.val (D.room t.val) ≤ 1 :=
    (D.sector i).all_short (D.outer_region hk l z i).2.2 t
  have := contact_pos (D.diff i t)
  split <;> omega

theorem outer_end (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+(Honey.enclosed D.A D.A).card) (t : D.Gate) :
    (D.room t.val).card=2*D.numRegion t+D.innerEnd t ∧
    D.numContact t=D.numRegion t := by
  have x := (D.outer_price hk l z).1
  have e : D.numContact t=D.numRegion t :=
    sum_congr rfl (fun i _ => D.outer_short hk l z i t)
  have u (a : D.Gate) : D.innerEnd a ≤ D.capSum a :=
    D.inner_cap a
  have v : D.capSum t ≤ D.innerEnd t := by
    by_contra! n
    exact (not_lt.mpr x) (sum_lt_sum (fun i _ => u i) ⟨t,mem_univ _,n⟩)
  change (D.room t.val).card-(D.numContact t+D.numRegion t) ≤ _ at v
  have w : D.numContact t+D.numRegion t + D.innerEnd t ≤ (D.room t.val).card := D.terminal_extra t
  omega

end Hex.Honey.World
