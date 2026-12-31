import PierBook

/-! Detect two external sides even if the second one contains another side of the first size. The latter is excluded by containment. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores
open Grow Grow.Saddle Grow.Saddle.Gauge
variable {A B C H S T U V X Y L M R J W : Finset Pt} {d e : ℕ} {c : Bool}

structure Trace (d e : ℕ) (A B S T X Y : Finset Pt) : Prop where
  fst : Ray A S X
  snd : Ray A T Y
  one : S.Nonempty
  two : T.Nonempty
  center : A \ (X ∪ Y)=B
  unique : read A e={T ∪ Y}
  outside : ¬ S ∪ X ⊆ T ∪ Y
  localize : ∀ F ∈ read A d, F=S ∪ X ∨ F ⊆ T ∪ Y
  here : S ∪ X ∈ read A d

theorem Trace.compare (x : Trace d e A B S T X Y) (y : Trace d e A C L M R J) :
    B=C ∧ S=L ∧ T=M ∧ X=R ∧ Y=J := by
  have r : T ∪ Y=M ∪ J := singleton_inj.mp (x.unique.symm.trans y.unique)
  obtain ⟨rfl,rfl⟩ := x.snd.equal y.snd r
  obtain ⟨rfl,rfl⟩ := x.fst.equal y.fst ((y.localize _ x.here).resolve_right x.outside)
  exact ⟨x.center.symm.trans y.center,rfl,rfl,rfl,rfl⟩

theorem Trace.map (x : Trace d e A B S T X Y) (F : Chart c) :
    Trace d e (A.image F.f) (B.image F.f) (S.image F.f) (T.image F.f)
      (X.image F.f) (Y.image F.f) := by
  refine ⟨x.fst.map F,x.snd.map F,x.one.image _,x.two.image _,?_,?_,?_,?_,?_⟩
  · rw [← image_union,← image_sdiff _ _ F.inj,x.center]
  · rw [read_move,x.unique,image_singleton,image_union]
  · rw [← image_union,← image_union]
    intro h
    apply x.outside
    intro p i
    obtain ⟨q,j,m⟩ := mem_image.mp (h (mem_image_of_mem F.f i))
    exact F.inj m ▸ j
  · rw [read_move]
    intro R i
    obtain ⟨K,k,rfl⟩ := mem_image.mp i
    rcases x.localize _ k with rfl|l
    · exact .inl (image_union ..)
    right
    rw [← image_union]
    exact image_mono F.f l
  rw [read_move,← image_union]
  exact mem_image_of_mem _ x.here

theorem trace_of_pair (s : Ray (A ∪ X ∪ Y) S X) (t : Ray (A ∪ X ∪ Y) T Y)
    (u : S.Nonempty) (v : T.Nonempty) (j : Disjoint S T) (a : S ⊆ A)
    (l : Disjoint A X) (r : Disjoint A Y)
    (m : (S ∪ X).card=d) (n : (T ∪ Y).card=e)
    (w : Yield (A ∪ X ∪ Y) Y d 1)
    (b : (read (A ∪ X ∪ Y) d).card≤2) (h : (read (A ∪ X ∪ Y) e).card≤1) :
    Trace d e (A ∪ X ∪ Y) A S T X Y := by
  have out : ¬ S ∪ X ⊆ T ∪ Y := by
    obtain ⟨p,i⟩ := u
    exact fun f => (mem_union.mp (f (mem_union_left _ i))).elim
      (disjoint_left.mp j i) (disjoint_left.mp r (a i))
  refine ⟨s,t,u,v,?_,?_,out,?_,s.here m⟩
  · rw [union_assoc,union_sdiff_cancel_right (disjoint_union_right.mpr ⟨l,r⟩)]
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (t.here n)) (by simpa using h)).symm
  obtain ⟨F,k,q⟩ := w
  obtain ⟨W,i⟩ := card_pos.mp k
  obtain ⟨z,p⟩ := q _ i
  have ne : S ∪ X ≠ W := fun f => out (by rw [f];exact p.trans subset_union_right)
  have all := eq_of_subset_of_card_le
    (insert_subset (s.here m) (singleton_subset_iff.mpr z))
    (by rw [card_insert_of_notMem (by simpa using ne),card_singleton];exact b)
  intro K j'
  rw [← all,mem_insert,mem_singleton] at j'
  exact j'.imp_right fun f => by rw [f];exact p.trans subset_union_right

end Shores
end Hex.Honey
