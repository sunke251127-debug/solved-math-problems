import SixProfiles
import Sextet

/-! At a leaf the colour opposite the unique attachment contributes
only private ends. If the two colour counts agree, every port has
weight one. This also rules out a single three-way attachment among
the short two-port and six-port regions. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


theorem short_leaf (hk : 3≤k) (a : Optimal D.A k) (v : D.joint i={t})
    (b : (D.figures i).q=2 ∨ (D.figures i).q=6) : D.valence i t=1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have d := D.separated (by omega) l
  have z := D.even_leaf hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 (i:=i) (t:=t)
    (by simp [v]) (by simp [v])
  suffices g : ∀ c, 2*(D.ports c i).card=(D.figures i).q by
    have r := z g
    unfold debit at r
    omega
  rcases b with p|p
  · have h (c : Bool) : 0<(D.ports c i).card := by
      obtain ⟨u,m,g⟩ := D.port_each c i
      exact card_pos.mpr ⟨u.val,D.atPort.mpr ⟨(D.near i u).mpr m,g⟩⟩
    intro c
    have := D.ports_count d i c
    have := h c
    have := h (!c)
    omega
  have r := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at r
  intro c
  rw [D.six_split d (D.optimal_compact hk a i) p (by omega),p]

theorem zero_opposite (hk : 3≤k) (a : Optimal D.A k) (v : D.JoinAt j i t)
    (h : D.valence i t=1) : t ∈ D.zeroPorts j := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have e : D.adjacentAreas t={i,j} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (D.at_area.mpr v.near)
      (singleton_subset_iff.mpr (D.at_area.mpr v.parent))) ?_
    rw [D.area_card,v.count]
    simp [v.sep]
  have f := D.valence_total (D.separated (by omega) l) x y t
  rw [e,sum_insert (by simp [v.sep]),sum_singleton,h] at f
  exact mem_filter.mpr ⟨v.joint,by omega⟩

theorem short_middle (hk : 3 ≤ k) (a : Optimal D.A k) (c : Fintype.card D.Area=3)
    (f : ∀ i, (D.figures i).q=2 ∨ (D.figures i).q=6) :
    ∃ j t u, t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j ∧ t ≠ u := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  letI := D.area_non (by omega) l
  obtain ⟨i⟩ := (inferInstance : Nonempty D.Area)
  obtain ⟨t,m⟩ := D.joint_exists (by omega) i
  have e : ∃ j ∈ D.adjacentAreas t, D.valence j t ≠ 1 := by
    by_contra! g
    have u := D.valence_total (D.separated (by omega) l) x y t
    rw [sum_congr rfl g,sum_const,nsmul_eq_mul,mul_one,D.area_card] at u
    have := (D.at_joint.mp m).2
    omega
  obtain ⟨j,h,n⟩ := e
  have p := D.at_joint.mpr ⟨D.at_area.mp h,(D.at_joint.mp m).2⟩
  have r : 1<(D.joint j).card := by
    by_contra! u
    exact n (D.short_leaf hk a (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr p) (by rw [card_singleton];exact u)).symm (f j))
  obtain ⟨u,z,w,b,y⟩ := one_lt_card.mp r
  obtain ⟨s,o,x₁,x₂,_⟩ := D.join_two hk a c z b y
  exact ⟨j,u,w,D.zero_opposite hk a x₁ (D.short_leaf hk a x₁.own (f s)),
    D.zero_opposite hk a x₂ (D.short_leaf hk a x₂.own (f o)),y⟩

end Hex.Honey.World
