import JoinRenewal

/-! A connector may spend one pin at each end. The upstream end is released after joining a long tail. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

theorem release_once {P : Patch} {V' W : Finset V} (p : V' ⊆ W)
    (live : ∀ v ∈ V', Live P.C v) (reset : Permits P W true) (f) (h : Legal P f)
    (bound : HeldAt P W (k-toll V' true f) f) : FreeAt P V' true k f := by
  intro L d
  by_cases a : L.card<k-toll V' true f
  · obtain ⟨g,m,t,r,y⟩ := bound L a
    exact ⟨g,m,t,r,.inl (fun v e => y _ (p e))⟩
  have t : ¬∀ v ∈ V', f v=true := by
    intro e
    rw [toll,if_pos e] at a
    omega
  obtain ⟨x,z,u⟩ : ∃ x ∈ V', f x≠true := by by_contra! e;exact t e
  have l : L.card=k-toll V' true f := by rw [toll,if_neg t] at a ⊢;omega
  by_cases hit : ∃ y ∈ L, y ∈ W
  · obtain ⟨y,b,c⟩ := hit
    have w := card_pos.mpr (show L.Nonempty from ⟨_,b⟩)
    obtain ⟨g,m,t,r,o⟩ := bound (L.erase y) (by rw [card_erase_of_mem b];omega)
    refine ⟨g,m,?_,r,.inl (fun v e => o _ (p e))⟩
    intro v b' e
    by_cases vb : v=y
    · exact o _ (vb.symm ▸ c)
    exact t _ (mem_erase.mpr ⟨vb,b'⟩) e
  let g : State := fun v => if v ∈ W then true else f v
  have off : ∀ v, Live P.C v → v ∉ W → g v=f v := fun _ _ n => if_neg n
  have on : ∀ v ∈ W, g v=true := fun _ m => if_pos m
  refine ⟨g,reset _ h _ off on,fun v m i => off _ i (fun r => hit ⟨_,m,r⟩),
    ⟨x,?_,fun e => u (e.symm.trans (on _ (p z)))⟩,.inr (fun _ m => on _ (p m))⟩
  exact live _ z

structure Connector (S X T : Finset Pt) (k : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  last : Flat T
  sub : T ⊆ X
  st : Apart S T
  witness : ∃ (P : Patch) (W : Finset V), P.C=areaOf (S ∪ X) ∧ Perfect P ∧
    verts S ⊆ W ∧ (∀ v ∈ W, Live P.C v) ∧ Disjoint (verts T) W ∧
    UniformOn P W ∧ Permits P W true ∧ Held P (verts T) ∧ Permits P (verts T) true ∧
    ∀ f, Legal P f → HeldAt P (verts T ∪ W) (k-toll (verts T) true f-toll (verts S) true f) f

end Hex.Honey
