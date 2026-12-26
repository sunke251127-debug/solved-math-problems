import Tone

/-! Charge a pin either to its unique region or to a nearest incident
region. The two-terminal region with a double contact is handled directly. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def billSet (p : D.Area → Bool) (r : D.Area → ℕ) (i : D.Area) :=
  (D.sites i).filter fun b => b ∈ pins D.le (D.layerBit p) ∧
    ((D.figures i).y ≠ 0 ∨ b ∈ D.middles i ∨
      (b ∈ D.starts (p i) ∧ D.layerBit p b=p i ∧
        ∀ j, b ∈ D.sites j → r i ≤ r j))

variable {p : D.Area → Bool} {r : D.Area → ℕ}

theorem bill_member (b1 : b ∈ D.billSet p r i) :
    b ∈ D.sites i ∧ b ∈ pins D.le (D.layerBit p) := by
  obtain ⟨m,h,_⟩ := mem_filter.mp b1
  exact ⟨m,h⟩

theorem bill_split (b1 : b ∈ D.billSet p r i) (y : (D.figures i).y=0) :
    b ∈ D.middles i ∨ (b ∈ D.ports (p i) i ∧ D.layerBit p b=p i ∧
        ∀ j, b ∈ D.sites j → r i ≤ r j) := by
  obtain ⟨m,_,g⟩ := mem_filter.mp b1
  exact (g.resolve_left (fun n => n y)).imp_right (fun h => ⟨D.atPort.mpr ⟨m,h.1⟩,h.2⟩)

theorem bill_all [Nonempty D.Area] (a : D.Separated) (p : D.Area → Bool) (r : D.Area → ℕ) :
    pins D.le (D.layerBit p) ⊆ univ.biUnion (D.billSet p r) := by
  intro b h
  by_cases n : b ∈ D.tops
  · let c := D.hue b
    have v : b ∈ D.starts c := (D.side_eq a (D.inTops.mp n)).mpr rfl
    by_cases e : D.layerBit p b=c
    · obtain ⟨i,m⟩ := D.inside_some b
      obtain ⟨j,t,g⟩ := exists_min_image (univ.filter fun j => b ∈ D.sites j) r
        ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩
      have l := (mem_filter.mp t).2
      have w := (D.layer_top a p v).mp e j l
      refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨l,h,.inr (.inr ?_)⟩⟩
      rw [w]
      exact ⟨v,e,fun u z => g _ (mem_filter.mpr ⟨mem_univ u,z⟩)⟩
    obtain ⟨i,m,u⟩ := D.layer_inactive a v h e
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨m,h,.inl u⟩⟩
  obtain ⟨i,m⟩ := D.middle_cover n
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(D.atMiddle.mp m).1,h,.inr (.inl m)⟩⟩

theorem forced_sum [Nonempty D.Area] (a : D.Separated) (p : D.Area → Bool) (r : D.Area → ℕ) :
    forcing D.A ≤ ∑ i, (D.billSet p r i).card := by
  exact (D.pin_count _ (D.layer_valid a p)).trans
    ((card_le_card (D.bill_all a p r)).trans card_biUnion_le)

theorem pay_double (h : (D.figures i).y ≠ 0) (p : D.Area → Bool) (r : D.Area → ℕ) :
    (D.billSet p r i).card ≤ 2 := by
  let Q := D.sector i
  obtain ⟨x,z,q,_⟩ := Q.double_case h
  have sub : D.billSet p r i ⊆ Q.near.image Subtype.val := by
    intro b hb
    obtain ⟨v,m,rfl⟩ := D.atSite.mp (D.bill_member hb).1
    obtain ⟨u,a,c⟩ := mem_verts.mp m
    have d : (Q.tags u).card=2 := by
      have e (k) (w : (Q.layer k).card=0) : (Q.tags u).card ≠ k :=
        fun g => notMem_empty _ (card_eq_zero.mp w ▸ (Q.at_layer.mpr ⟨a,g⟩))
      have := e 0 z
      have := e 1 x
      have := Q.max_two a
      omega
    have f := Q.filled a d c
    rw [Q.T.mergeV] at f
    obtain ⟨t,w,k⟩ := mem_biUnion.mp f
    exact mem_image.mpr ⟨t,Q.incident a w,(D.labelled.mp (D.room_verts _ k)).2.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans q.le)

end Hex.Honey.World
