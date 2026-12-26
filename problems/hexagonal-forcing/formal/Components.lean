import Pieces
namespace Hex.Honey
open Finset
open scoped Classical

def Stable (A : Finset Pt) (P : Pt → Prop) :=
  ∀ a ∈ A, ∀ b ∈ A, Adj a b → P a → P b
def linkedIn (A : Finset Pt) (p q : Pt) :=
  ∀ P, Stable A P → P p → P q
noncomputable def component (A : Finset Pt) (p : Pt) := A.filter (linkedIn A p)
noncomputable def components (A : Finset Pt) := A.image (component A)
abbrev Zone (A : Finset Pt) := ↥(components A)
variable {A : Finset Pt} {p q r : Pt}
theorem linkedIn.refl (A p) : linkedIn A p p := fun _ _ => id
theorem linkedIn.trans (h : linkedIn A p q) (g : linkedIn A q r) : linkedIn A p r :=
  fun P m a => g P m (h P m a)
theorem linkedIn.symm (h : linkedIn A p q) : linkedIn A q p := by
  intro P step t
  by_contra n
  exact h (fun x => ¬P x) (fun _ u _ v g a b => a (step _ v _ u g.symm b)) n t

theorem in_component : q ∈ component A p ↔ q ∈ A ∧ linkedIn A p q := mem_filter

theorem component_eq (h : linkedIn A p q) : component A p=component A q := by
  ext s
  rw [in_component,in_component]
  exact and_congr_right (fun _ => ⟨h.symm.trans,h.trans⟩)

theorem component_non (m : p ∈ A) : p ∈ component A p :=
  in_component.mpr ⟨m,linkedIn.refl _ _⟩

theorem adj_linked (m : p ∈ A) (n : q ∈ A) (h : Adj p q) :
    linkedIn A p q := fun _ step => step _ m _ n h

theorem component_link (A : Finset Pt) (p : Pt) : Meets (component A p) := by
  intro P step a ha t b hb
  have g : Stable A (fun x => x ∈ component A p ∧ P x) := by
    rintro q m r n h ⟨qm,z⟩
    have rm := in_component.mpr ⟨n,(in_component.mp qm).2.trans (adj_linked m n h)⟩
    exact ⟨rm,step q qm r rm h z⟩
  have y := (in_component.mp ha).2.symm.trans (in_component.mp hb).2
  exact (y _ g ⟨ha,t⟩).2

theorem component_orbit (A : Finset Pt) (z : Zone A) :
    ∃ p ∈ A, component A p=z.val := mem_image.mp z.property
theorem zone_sub (z : Zone A) : z.val ⊆ A := by
  obtain ⟨p,_,a⟩ := component_orbit A z
  rw [← a]
  exact filter_subset ..
theorem zone_here (m : p ∈ A) : ∃ z : Zone A, p ∈ z.val :=
  ⟨⟨component A p,mem_image_of_mem _ m⟩,component_non m⟩

noncomputable def regions (A : Finset Pt) : Pieces (Zone A) where
  set := Subtype.val
  non z := by
    obtain ⟨p,m,a⟩ := component_orbit A z
    exact ⟨p,by rw [← a];exact component_non m⟩
  link z := by
    obtain ⟨p,_,a⟩ := component_orbit A z
    rw [← a]
    exact component_link _ _
  sep := by
    intro u v ne
    rw [disjoint_left]
    intro w a b
    apply ne
    apply Subtype.ext
    obtain ⟨p,_,h⟩ := component_orbit A u
    obtain ⟨q,_,g⟩ := component_orbit A v
    rw [← h] at a ⊢
    rw [← g] at b ⊢
    obtain ⟨s,m,r⟩ := mem_verts.mp a
    obtain ⟨t,n,k⟩ := mem_verts.mp b
    obtain ⟨sm,hs⟩ := in_component.mp m
    obtain ⟨tn,ht⟩ := in_component.mp n
    apply component_eq
    have e : linkedIn A s t := by
      rcases share_corner r k with rfl|x
      · exact linkedIn.refl _ _
      · exact adj_linked sm tn x
    exact (hs.trans e).trans ht.symm

theorem regions_all (A : Finset Pt) : (regions A).all=A := by
  ext p
  rw [(regions A).at_all]
  exact ⟨fun ⟨z,m⟩ => zone_sub z m,zone_here⟩
end Hex.Honey
