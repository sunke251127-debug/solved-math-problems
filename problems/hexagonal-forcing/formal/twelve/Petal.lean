import CompareSides

/-! An exterior part has a prescribed size and can meet the rest of the shape only along its socket. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}
variable {n m k : ℕ}


structure Petal (A B S X : Finset Pt) (n : ℕ) : Prop where
  small : n<101
  sub : X ⊆ A
  size : X.card=n
  clear : Disjoint B X
  exit : ∀ p ∈ X, ∀ q ∈ A, Adj p q → q ∉ X → q ∈ B ∧ q ∈ S

theorem petal (z : A=B ∪ X ∪ Y) (g : Apart X Y)
    (u : Disjoint B X) (v : Apart (B \ S) X) (s : X.card=n) (l : n<101) :
    Petal A B S X n := by
  refine ⟨l,by rw [z];exact subset_union_right.trans subset_union_left,s,u,?_⟩
  intro p m q i d j
  have h : q ∈ B := by
    rw [z] at i
    exact (mem_union.mp ((mem_union.mp i).resolve_right
      (fun x => g _ m _ x (.inr d)))).resolve_right j
  exact ⟨h,Classical.byContradiction (fun w => v _ (mem_sdiff.mpr ⟨h,w⟩) _ m (.inr d.symm))⟩

theorem Petal.hits (a : Petal A B S X n) (b : Petal A B T Y m)
    (z : Optimal A 12) (v : Touching X Y) : Touching S T := by
  obtain ⟨x,m,n⟩ := v
  have u : X ∩ Y ⊆ X := inter_subset_left
  have r : (X ∩ Y).card<A.card := by
    have h : A.card=101 := z.2.2.2.trans (by rw [formula];decide)
    exact (card_le_card u).trans_lt (by rw [a.size,h];exact a.small)
  obtain ⟨q,i,w,p,e,d⟩ := frontier_cell ⟨x,mem_inter.mpr ⟨m,n⟩⟩ z.1.2.1 (u.trans a.sub) r
  obtain ⟨f,g⟩ := mem_inter.mp e
  have h : q ∈ B := by
    by_cases j : q ∈ X
    · exact (b.exit p g q i d (fun t => w (mem_inter.mpr ⟨j,t⟩))).1
    exact (a.exit p f q i d j).1
  exact ⟨q,(a.exit p f q i d (disjoint_left.mp a.clear h)).2,
    (b.exit p g q i d (disjoint_left.mp b.clear h)).2⟩

theorem Petal.map (a : Petal A B S X n) (g : Pose) :
    Petal (A.image g.map) (B.image g.map) (S.image g.map) (X.image g.map) n := by
  rw [← funext g.action]
  refine ⟨a.small,image_mono _ a.sub,by rw [card_image_of_injective _ g.chart.inj,a.size],?_,?_⟩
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


theorem petal_three {W : Finset Pt} (z : A=B ∪ X ∪ Y ∪ W) (g : Apart X Y)
    (a : Apart X W) (u : Disjoint B X) (v : Apart (B \ S) X) (s : X.card=n) (l : n<101) :
    Petal A B S X n := by
  apply petal (Y:=Y ∪ W) (by rw [z,union_assoc]) _ u v s l
  intro p i q j
  exact (mem_union.mp j).elim (g _ i _) (a _ i _)

theorem Petal.include_one {W Z : Finset Pt} (o : Optimal A 12) (z : A=B ∪ X ∪ Y ∪ W)
    (p : Petal A B R Z n) (b : Petal A B T Y m) (c : Petal A B K W k)
    (l : ¬Touching R T) (r : ¬Touching R K) : Z ⊆ X := by
  intro x u
  have h := p.sub u
  rw [z] at h
  have f : x ∉ Y := fun t => l (p.hits b o ⟨_,u,t⟩)
  have g : x ∉ W := fun t => r (p.hits c o ⟨_,u,t⟩)
  exact (mem_union.mp ((mem_union.mp ((mem_union.mp h).resolve_right g)).resolve_right f)).resolve_left
    (disjoint_right.mp p.clear u)

end Saddle
end Grow
end Hex.Honey
