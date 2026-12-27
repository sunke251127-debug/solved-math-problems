import DeepCells
import TreeParity

/-! Choose one exposed side per outer cell. Removing those sides
leaves a connected spanning subgraph. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

structure BoundaryPick (A : Finset Pt) (B : Finset Seg) : Prop where
  border : B ⊆ rim A
  meets : ∀ p ∈ A, ¬Wrapped A p → ∃ e ∈ B, e ∈ sides p
  single : ∀ p ∈ A, ∀ e ∈ B, e ∈ sides p → ∀ d ∈ B, d ∈ sides p → e=d
  count : B.card+(enclosed A A).card=A.card

theorem pick_sides (A : Finset Pt) : ∃ B, BoundaryPick A B := by
  let O := A.filter fun p => ¬Wrapped A p
  have room (a : ↥O) : ∃ i, a.val + dir i ∉ A := not_forall.mp (mem_filter.mp a.property).2
  choose i miss using room
  let take (a : ↥O) := side a.val (i a)
  have owner {p : Pt} (a : ↥O) (m : p ∈ A) (h : take a ∈ sides p) : p=a.val :=
    ((side_cell _ _ _).mp h).resolve_right (fun u => miss a (u ▸ m))
  have inj : Function.Injective take := by
    intro a b eq
    apply Subtype.ext
    exact owner b (mem_filter.mp a.property).1 (by rw [← eq]; exact has_side ..)
  refine ⟨O.attach.image take,?_,?_,?_,?_⟩
  · intro b m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact mem_rim.mpr ⟨_,(mem_filter.mp a.property).1,_,miss a,rfl⟩
  · intro p m h
    let a : ↥O := ⟨p,mem_filter.mpr ⟨m,h⟩⟩
    exact ⟨take a,mem_image_of_mem _ (mem_attach _ _),has_side ..⟩
  · intro q mq e me u d md w
    obtain ⟨a,_,rfl⟩ := mem_image.mp me
    obtain ⟨b,_,rfl⟩ := mem_image.mp md
    exact congrArg take (Subtype.ext ((owner a mq u).symm.trans (owner b mq w)))
  · rw [card_image_of_injective _ inj,card_attach,add_comm]
    exact card_filter_add_card_filter_not (s:=A) (Wrapped A)

theorem BoundaryPick.sub (b : BoundaryPick A B) : B ⊆ edges A := b.border.trans (rim_sub A)

theorem BoundaryPick.connected (b : BoundaryPick A B) (a : Flat A) :
    net.Good (verts A) (edges A \ B) := by
  have g := a.linked.good
  refine ⟨fun e m => g.sub _ (mem_sdiff.mp m).1,?_⟩
  intro P go
  apply g.conn P
  intro e h
  by_cases m : e ∈ B
  · obtain ⟨p,t,u⟩ := mem_edges.mp h
    have s : sides p ⊆ edges A := fun d r => mem_edges.mpr ⟨p,t,r⟩
    have ev : ∀ w, net.degree (sides p) w % 2=0 := by rw [← rim_one]; exact even_rim _
    exact g.even_cut s ev u P (fun d r ne => go _ (mem_sdiff.mpr
      ⟨s r,fun mb => ne (b.single p t d mb r e m u)⟩))
  exact go _ (mem_sdiff.mpr ⟨h,m⟩)

theorem rim_cap : rim (S ∩ U) ⊆ rim S ∪ rim U := by
  intro e m
  obtain ⟨p,x,i,y,rfl⟩ := mem_rim.mp m
  simp only [mem_union,side_rim]
  rw [mem_inter] at x y
  tauto

theorem rim_original (a : e ∈ rim A) (s : S ⊆ A) (u : U ⊆ A) (h : e ∈ rim (S ∩ U)) :
    e ∈ rim S ∧ e ∈ rim U := by
  obtain ⟨p,_,i,miss,rfl⟩ := mem_rim.mp a
  simp only [side_rim,mem_inter] at h ⊢
  have x := mt (@s (p+dir i)) miss
  have y := mt (@u (p+dir i)) miss
  tauto
end Hex.Honey
