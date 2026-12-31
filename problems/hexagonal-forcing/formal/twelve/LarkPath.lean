import ReedVenue

/-! Two anchored branches. Keep the proof of the terminal fee when passing to the two-edge representation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {Z S : Stock} {A : Finset Pt}

theorem bend8 (a : Optimal D.A 10) (b : D.StandardHub i)
    (p : t ∈ D.joint j) (g : t ∈ D.joint i) (pair : D.numRegion t=2)
    (x : D.JoinAt i r u) (d : t≠u) (l : Plate r 8 0) (n : (D.clip r).card=31)
    (h : i≠j) (o : r≠j) :
    ∃ y : D.BentNine j t 8, Plate y.tip 8 0 ∧ (D.clip y.tip).card=31 := by
  have sep := D.separated (by decide : 2≤10) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨w,c,z⟩ := D.standard_pair sep b g
  have e : u=w := mem_singleton.mp ((mem_insert.mp (z ▸ x.joint :
    u ∈ ({t,w} : Finset D.Gate))).resolve_left d.symm)
  subst w
  have g₀ : r ∉ D.hubs := fun y => by have := (D.atHub.mp y).1;have := l.1;omega
  exact ⟨⟨i,r,u,p,g,b.1,x,g₀,l.1,o,h,c,z,pair⟩,l,n⟩

theorem opposing (a : Optimal D.A 10) (b : D.Binary)
    (x : D.BentNine j t 2) (y : D.BentNine j u 8)
    (ne : t≠u) (q : (D.figures j).q=6)
    (z : D.FaceSide j u S y.path.cells) (n : (D.clip y.tip).card=31) :
    D.TwoSides j t u addV S := by
  have d := x.path.separate y.path b ne
  refine ⟨_,_,?_,Trio.light_face (by decide) a b x,z,d⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  obtain ⟨hy,ly⟩ := y.path.sizes (by decide) a
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hx) hy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.path.clear b,d.disj⟩),
    card_union_of_disjoint (x.path.clear b),lx,ly,(D.clip_counts (by decide) a _).1 x.leaf,
    (D.clip_counts (by decide) a j).2.2.2 q,n,a.2.2.2,formula]
  decide

end Books.Reed
end Hex.Honey
