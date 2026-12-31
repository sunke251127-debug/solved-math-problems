import StarBranch
import Post6A
import Post6B
import Post6C
import Post6D

/-! From four independent wing menus to a complete geometric cover of the star class. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow World
variable {X Y Z W : List Pt}

def starList (X Y Z W : List Pt) := hubCells ++ X ++ Y ++ Z ++ W

structure Clear4 (X Y Z W : List Pt) : Prop where
  ab : Apart X.toFinset Y.toFinset
  ac : Apart X.toFinset Z.toFinset
  ad : Apart X.toFinset W.toFinset
  bc : Apart Y.toFinset Z.toFinset
  bd : Apart Y.toFinset W.toFinset
  cd : Apart Z.toFinset W.toFinset

def Covers4 (L : Stock) : Prop :=
  ∀ X ∈ side6A, ∀ Y ∈ side6B, ∀ Z ∈ side6C, ∀ W ∈ side6D, Clear4 X Y Z W →
    Within L (starList X Y Z W).toFinset

namespace World
variable (D : World) {r : D.Area} {c : Bool} {F : Chart c}

theorem whole_star (a : Optimal D.A 12) (z : D.Tree12 r .star4)
    (b : D.clip r=hubCells.toFinset.image F.f)
    (u : D.StarBranch r F postA X) (v : D.StarBranch r F postB Y)
    (w : D.StarBranch r F postC Z) (q : D.StarBranch r F south4 W) :
    Clear4 X Y Z W ∧ D.A=(starList X Y Z W).toFinset.image F.f := by
  have ab := D.star_apart u v (by decide +kernel)
  have ac := D.star_apart u w (by decide +kernel)
  have ad := D.star_apart u q (by decide +kernel)
  have bc := D.star_apart v w (by decide +kernel)
  have bd := D.star_apart v q (by decide +kernel)
  have cd := D.star_apart w q (by decide +kernel)
  refine ⟨⟨Apart.back F ab,Apart.back F ac,Apart.back F ad,Apart.back F bc,
    Apart.back F bd,Apart.back F cd⟩,?_⟩
  simp only [starList,List.toFinset_append,image_union,← b]
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (union_subset (union_subset
      (D.clip_card (D.optimal_compact (by decide) a r)).1 u.sub) v.sub) w.sub) q.sub)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
       ⟨disjoint_union_left.mpr ⟨q.dis,ad.disj⟩,bd.disj⟩,cd.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
       ⟨w.dis,ac.disj⟩,bc.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨v.dis,ab.disj⟩),
    card_union_of_disjoint u.dis,u.size,v.size,w.size,q.size,
    (D.clip_counts (by decide) a r).2.1 (z.four_ports a).1,a.2.2.2,formula]
  decide

end World

theorem cover_star12 {L : Stock} (p : Covers4 L) (h : Class12 .star4 A) :
    Within L A := by
  obtain ⟨a,D,rfl,r,z⟩ := h
  obtain ⟨_,F,b,w⟩ := D.full_hub (by decide) a (z.four_ports a).1
  obtain ⟨X,x,u⟩ := D.star_prop a z b w (by decide +kernel) side6A_pass
  obtain ⟨Y,y,v⟩ := D.star_prop a z b w (by decide +kernel) side6B_pass
  obtain ⟨Z,l,j⟩ := D.star_prop a z b w (by decide +kernel) side6C_pass
  obtain ⟨W,n,q⟩ := D.star_prop a z b w (by decide +kernel) side6D_pass
  obtain ⟨e,f⟩ := D.whole_star a z b u v j q
  obtain ⟨B,g,t⟩ := p X x Y y Z l W n e
  exact ⟨B,g,t.trans ⟨_,F,f⟩⟩

end Hex.Honey
