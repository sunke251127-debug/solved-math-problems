import RoomStart

/-! Read all occupied neighbouring cells directly in the board. The docking theorem supplies one distinct cell for each incident region. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X P : Finset Pt} {t : D.Gate}

def spots (A X : Finset Pt) := A ∩ halo X

def admitted (X : Finset Pt) (c : Bool) :=
  (halo X).filter (fun p => degreeA X p=2 ∧ runs (ringBits X p) c)

def spaced (P : Finset Pt) := ∀ p ∈ P, ∀ q ∈ P, ¬Adj p q

instance spacedDec (P : Finset Pt) : Decidable (spaced P) := by
  unfold spaced
  infer_instance

theorem trim_at (hk : 2≤k) (a : Optimal D.A k) (t : D.Gate) : D.Trim t :=
  D.trimmed hk (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1 t ((D.clean_min a.2.2.1 a.2.2.2).2.2 t)

theorem spots_lower (z : D.Trim t) :
    (D.room t.val).card ≤ 2*(spots D.A (D.room t.val)).card := by
  let U := D.adjacentAreas t
  have pin (i : ↥U) : ∃ p, p ∈ i.val.val ∧ p ∈ spots D.A (D.room t.val) := by
    obtain ⟨F,g⟩ := D.dock_exists (z.small i.val) (D.at_area.mp i.property)
    refine ⟨_,g.pos,mem_inter.mpr ⟨D.area_sub _ g.pos,in_halo.mpr ⟨?_,?_⟩⟩⟩
    · exact ⟨_,g.left,F.adj (by decide +kernel)⟩
    exact disjoint_left.mp (D.diff _ t) g.pos
  choose f h u using pin
  have e : Function.Injective f := by
    intro i j q
    exact Subtype.ext ((regions D.rest).unique_cell (h i) (q.symm ▸ h j))
  have y := card_le_card (show univ.image f ⊆ spots D.A (D.room t.val) by
    intro p r
    obtain ⟨i,_,rfl⟩ := mem_image.mp r
    exact u i)
  rw [card_image_of_injective _ e,card_univ,Fintype.card_coe] at y
  change (D.adjacentAreas t).card ≤ _ at y
  rw [D.area_card] at y
  rw [z.size]
  omega

theorem spots_allowed (z : D.Trim t) :
    spots D.A (D.room t.val) ⊆ admitted (D.room t.val) (D.hue t.val) ∧
    spaced (spots D.A (D.room t.val)) := by
  have f : spots D.A (D.room t.val) ⊆ contact D.rest (D.room t.val) := by
    intro p m
    obtain ⟨g,n⟩ := mem_inter.mp m
    obtain ⟨⟨q,u,l⟩,d⟩ := in_halo.mp n
    refine in_contact.mpr ⟨mem_sdiff.mpr ⟨g,?_⟩,q,u,l.symm⟩
    intro a
    obtain ⟨x,h⟩ := D.terminals.at_all.mp a
    have e : t=x := D.terminals.unique_adj u h l
    exact d (e.symm ▸ h)
  refine ⟨?_,fun p m q n => z.slim.sparse p (f m) q (f n)⟩
  intro p r
  obtain ⟨m,n⟩ := mem_inter.mp r
  exact mem_filter.mpr ⟨n,z.slim.size p (f r),D.runs_cell (D.gate t) m (in_halo.mp n).2⟩

end Grow.Rooms

end Hex.Honey
