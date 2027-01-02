import CliffMenu
import CliffTwo
import ShortFork
import ReedVenue

/-! Identify a two-clip branch and its zero-weight contacts from the order-ten tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {Z S T : Stock}

theorem short_hinge (a : Optimal D.A 10) (m : state D i=(10,2,2,6,0))
    (p : t ∈ D.joint j) (g : t ∈ D.joint i) (pair : D.numRegion t=2)
    (x : D.JoinAt i r u) (ne : t≠u) (l₀ : (D.figures r).q=2)
    (h : i≠j) (o : r≠j) : ∃ y : D.FarLeg j t, y.NeutralTwo := by
  obtain ⟨_,n,d,q,v⟩ := (state_iff a).mp m
  have e : D.joint i={t,u} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset g (singleton_subset_iff.mpr x.joint)) (by simp [n,ne])
  have b := D.joint_cost_two (by decide) a e ne
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have t₁ := D.debit_range (by decide) l z (D.at_area.mpr (D.at_joint.mp g).1)
  have t₂ := D.debit_range (by decide) l z (D.at_area.mpr x.parent)
  rw [debit,pair] at t₁
  rw [debit,x.count] at t₂
  refine ⟨⟨i,r,u,p,g,x,o,h,ne,e,pair⟩,?_,q,v,mem_filter.mpr ⟨g,?_⟩,mem_filter.mpr ⟨x.joint,?_⟩,l₀⟩
  · change D.target i=2
    unfold demand gap at d
    omega
  · change D.valence i t=0
    omega
  change D.valence i u=0
  omega

theorem bent_four (a : Optimal D.A 10) (b : D.StandardHub i)
    (p : t ∈ D.joint j) (g : t ∈ D.joint i) (pair : D.numRegion t=2)
    (x : D.JoinAt i r u) (d : t≠u) (l : D.tag r=4)
    (h : i≠j) (o : r≠j)
    (v : ∀ s : Seat, s=postB ∨ s=postC → PathFringe hubCells postA s S add4) :
    ∃ y : D.FarLeg j t, y.Represents S ∧ y.cells.card=27 := by
  have hk : 3≤10 := by decide
  have sep := D.separated (by decide : 2≤10) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨w,c,z⟩ := D.standard_pair sep b g
  have e : u=w := mem_singleton.mp ((mem_insert.mp (z ▸ x.joint :
    u ∈ ({t,w} : Finset D.Gate))).resolve_left d.symm)
  subst w
  let y : D.FarLeg j t := ⟨i,r,u,p,g,x,o,h,d,z,pair⟩
  have o := D.four_branch hk a x.own l
  obtain ⟨s,_,F,k,f,m,n⟩ := D.hub_form hk a b.1 y.inside x.parent c
  refine ⟨y,y.by_fringe hk a o add4_checked f m n (v _ k),?_⟩
  exact (y.sizes hk a).2.trans (by
    change (D.clip i).card+(D.clip r).card=27
    rw [(D.clip_counts hk a i).2.1 b.1,((D.more_sizes hk a r).1 l).1])

theorem join_both (a : Optimal D.A 10) (b : D.Binary) (x : D.BentNine j t 6)
    (y : D.FarLeg j u) (ne : u≠t) (q : (D.figures j).q=6)
    (h : y.cells.card=27) (r : y.Represents S) (m : TailList S T) :
    D.TwoSides j u t T addW := by
  have d := (x.path.different_legs y b ne.symm).symm
  have arm : D.FaceSide j u T y.cells := by
    refine ⟨y.away b,fun _ _ _ e => ?_⟩
    exact y.in_frame b (D.trim_optimal (by decide) a u) e r m
  refine ⟨_,_,?_,arm,full_face a b x,d⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  have hy := (y.sizes (by decide) a).1
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hy) hx)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨x.path.clear b,d.disj⟩),
    card_union_of_disjoint (y.clear b),lx,h,(D.clip_counts (by decide) a _).2.2.2 x.leaf,
    (D.clip_counts (by decide) a j).2.2.2 q,a.2.2.2,formula]
  decide

end Books.Reed
end Hex.Honey
