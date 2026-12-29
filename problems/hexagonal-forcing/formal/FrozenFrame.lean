import FlatMass
import ContactTree

/-! A unique positive-defect node contains every ternary terminal.
Negative incidences in the remaining regions are necessarily charged
one unit, and at most one can occur on a branch toward this node. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


structure FrozenFrame (r : D.Area) : Prop where
  sep : D.Separated
  disjoint : ∀ t, t ∉ D.joint r → (D.adjacentAreas t).card≤2
  total : ∀ t, (∑ i ∈ D.adjacentAreas t, D.valence i t)=1
  upper : ∀ i, ∀ t ∈ D.joint i, D.valence i t≤1
  nonneg : ∀ i, ∀ t ∈ D.joint i, t ∉ D.joint r → 0≤D.valence i t
  pass : ∀ i, i ≠ r → (∀ t ∈ D.joint i, 0≤D.valence i t) → D.CanPass i
  minus : ∀ i, i ≠ r → ∀ t ∈ D.joint i, D.valence i t<0 →
    D.valence i t= -1 ∧ D.fee i=1 ∧
      (((∑ u ∈ D.joint i, D.debit i u)=2 ∧ floorSix (D.joint i).card≤(D.cold i).card) ∨
       ((∑ u ∈ D.joint i, D.debit i u)=4 ∧ 6≤(D.cold i).card))

theorem next_flat (hk : 3≤k) (a : Optimal D.A k) (g : D.gap i≤1) :
    (D.figures i).D=0 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have v := (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).2.1
  omega

theorem outside_binary (hk : 3≤k) (a : Optimal D.A k) (g : 2≤D.gap r)
    (h : t ∉ D.joint r) : (D.adjacentAreas t).card≤2 := by
  rw [D.area_card]
  by_contra n
  have v := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.2.2.1 (by omega)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (D.adjacentAreas t ∩ D.positiveRegions).card by omega)
  obtain ⟨p,e⟩ := mem_inter.mp m
  have b := (mem_filter.mp e).2
  by_cases y : i=r
  · subst i
    exact h (D.at_joint.mpr ⟨D.at_area.mp p,by omega⟩)
  rw [D.next_flat hk a (D.large_fee hk a g y)] at b
  omega

theorem negative_facts (hk : 3≤k) (a : Optimal D.A k) (g : D.gap i≤1)
    (p : t ∈ D.joint i) (h : D.valence i t<0) :
    D.valence i t= -1 ∧ D.fee i=1 ∧
      (((∑ u ∈ D.joint i, D.debit i u)=2 ∧ floorSix (D.joint i).card≤(D.cold i).card) ∨
       ((∑ u ∈ D.joint i, D.debit i u)=4 ∧ 6≤(D.cold i).card)) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have f := D.next_flat hk a g
  have d := D.separated (by omega) l
  have u (v) (b : v ∈ D.joint i) := D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)
  have w : D.valence i t= -1 := by
    have y := (u _ p).2
    have e := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
    unfold debit at y
    omega
  have c := single_le_sum (f:=D.debit i) (fun v b => (u v b).1) p
  rw [D.shared_debit hk l z,demand,debit,w,f] at c
  have y := D.gap_rule hk l z i
  have fee : D.gap i=1 := by
    by_contra n
    rcases y.2.2 (by omega) with b|b
    · exact h.ne (D.standard_slot d b p).1
    have := b.1
    omega
  have m := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at m
  have e : (D.figures i).q=4 ∨ (D.figures i).q=6 := by omega
  rw [D.shared_debit hk l z,demand]
  refine ⟨w,by rw [World.fee,fee];decide,?_⟩
  rcases e with q|q
  · have b := Charge.Menu2A.checked.quiet_hub (by decide +kernel)
      (D.optimal_compact hk a i) d (D.four_cells hk a (D.atHub.mpr ⟨q,f⟩))
    exact .inr ⟨by omega,b⟩
  exact .inl ⟨by omega,D.reserve_six hk a d q f _ (Subset.refl _)⟩

theorem frozen_frame (hk : 3≤k) (a : Optimal D.A k) (g : 2≤D.gap r) :
    D.FrozenFrame r := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have s := D.separated (by omega) l
  obtain ⟨_,p,q⟩ := D.side_totals hk l z
  refine ⟨s,fun _ => D.outside_binary hk a g,D.valence_total s p q,?_,?_,
    fun _ n => D.can_pass hk a (D.large_fee hk a g n),fun _ n _ =>
      D.negative_facts hk a (D.large_fee hk a g n)⟩
  · intro i t b
    have h := (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)).1
    unfold debit at h
    omega
  intro i t b y
  have h := (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)).2
  have e := D.outside_binary hk a g y
  rw [D.area_card] at e
  unfold debit at h
  omega

end Hex.Honey.World
