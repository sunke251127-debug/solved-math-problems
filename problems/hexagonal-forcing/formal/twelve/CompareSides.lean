import SeatsReady

/-! If two branches in presentations of one tile overlap, the two sockets overlap as well. Connectedness of the separate arms is unnecessary. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}


structure Side (A B S X : Finset Pt) : Prop where
  sub : X ⊆ A
  size : X.card=35
  clear : Disjoint B X
  exit : ∀ p ∈ X, ∀ q ∈ A, Adj p q → q ∉ X → q ∈ B ∧ q ∈ S

theorem side_of_pair (z : A=B ∪ X ∪ Y) (g : Apart X Y)
    (u : Disjoint B X) (v : Apart (B \ S) X) (s : X.card=35) :
    Side A B S X := by
  refine ⟨by rw [z];exact subset_union_right.trans subset_union_left,s,u,?_⟩
  intro p m q i d j
  have h : q ∈ B := by
    rw [z] at i
    exact (mem_union.mp ((mem_union.mp i).resolve_right
      (fun x => g _ m _ x (.inr d)))).resolve_right j
  exact ⟨h,Classical.byContradiction (fun w => v _ (mem_sdiff.mpr ⟨h,w⟩) _ m (.inr d.symm))⟩

def Touching (S T : Finset Pt) : Prop := ∃ p ∈ S, p ∈ T

theorem Side.hits (a : Side A B S X) (b : Side A B T Y)
    (z : Optimal A 12) (v : Touching X Y) : Touching S T := by
  obtain ⟨x,m,n⟩ := v
  have u : X ∩ Y ⊆ X := inter_subset_left
  have r : (X ∩ Y).card<A.card := by
    have h : A.card=101 := z.2.2.2.trans (by rw [formula];decide)
    exact (card_le_card u).trans_lt (by rw [a.size,h];decide)
  obtain ⟨q,i,w,p,e,d⟩ := frontier_cell ⟨x,mem_inter.mpr ⟨m,n⟩⟩ z.1.2.1 (u.trans a.sub) r
  obtain ⟨f,g⟩ := mem_inter.mp e
  have h : q ∈ B := by
    by_cases j : q ∈ X
    · exact (b.exit p g q i d (fun t => w (mem_inter.mpr ⟨j,t⟩))).1
    exact (a.exit p f q i d j).1
  exact ⟨q,(a.exit p f q i d (disjoint_left.mp a.clear h)).2,
    (b.exit p g q i d (disjoint_left.mp b.clear h)).2⟩

theorem Side.map (a : Side A B S X) (g : Pose) :
    Side (A.image g.map) (B.image g.map) (S.image g.map) (X.image g.map) := by
  rw [← funext g.action]
  refine ⟨image_mono _ a.sub,by rw [card_image_of_injective _ g.chart.inj,a.size],?_,?_⟩
  · apply disjoint_left.mpr
    intro y i j
    obtain ⟨x,u,rfl⟩ := mem_image.mp i
    obtain ⟨z,v,t⟩ := mem_image.mp j
    exact disjoint_left.mp a.clear u (g.chart.inj t ▸ v)
  intro p m q n d h
  obtain ⟨p,i,rfl⟩ := mem_image.mp m
  obtain ⟨q,j,rfl⟩ := mem_image.mp n
  have u := a.exit p i q j (g.chart.reflect d) (fun t => h (mem_image_of_mem _ t))
  exact ⟨mem_image_of_mem _ u.1,mem_image_of_mem _ u.2⟩

end Saddle
end Grow
end Hex.Honey
