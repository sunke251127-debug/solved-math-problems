import ThreeSocket

/-! The initial end of a branch may be a proper subset of a
four-cell terminal. Releasing this terminal recovers the lost pin exactly. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

theorem release_end {P : Patch} {V' W : Finset V} (p : V' ⊆ W)
    (live : ∀ v ∈ V', Live P.C v) (reset : Permits P W true) (bound : ∀ f, Legal P f → HeldAt P W k f)
    (f) (h : Legal P f) : FreeAt P V' true (k+toll V' true f) f := by
  intro L d
  by_cases a : L.card<k
  · obtain ⟨g,m,t,r,y⟩ := bound f h L a
    exact ⟨g,m,t,r,.inl (fun v e => y _ (p e))⟩
  have t : ¬∀ v ∈ V', f v=true := by
    intro e
    rw [toll,if_pos e] at d
    omega
  obtain ⟨x,z,u⟩ : ∃ x ∈ V', f x≠true := by by_contra! e;exact t e
  have l : L.card=k := by unfold toll at d;split at d <;> omega
  by_cases hit : ∃ y ∈ L, y ∈ W
  · obtain ⟨y,b,c⟩ := hit
    have w := card_pos.mpr (show L.Nonempty from ⟨_,b⟩)
    obtain ⟨g,m,t,r,o⟩ := bound f h (L.erase y) (by rw [card_erase_of_mem b];omega)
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

structure Renewal (S X T : Finset Pt) (k : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  last : Flat T
  sub : T ⊆ X
  st : Apart S T
  witness : ∃ (P : Patch) (W : Finset V), P.C=areaOf (S ∪ X) ∧ Perfect P ∧
    verts S ⊆ W ∧ (∀ v ∈ W, Live P.C v) ∧ Disjoint (verts T) W ∧
    UniformOn P W ∧ Permits P W true ∧ Held P (verts T) ∧ Permits P (verts T) true ∧
    ∀ f, Legal P f → HeldAt P (verts T ∪ W) (k-toll (verts T) true f) f

end Hex.Honey
