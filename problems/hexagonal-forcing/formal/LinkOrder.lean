import MaskOrder
import Coding
import LocalOrder

/-! A table of first steps turns a proposed strict order into a proof
that it describes exactly the monotone assignments of the mesh. -/
namespace Hex.Honey
open Finset Frontier

namespace Links
variable {m d : ℕ} (E : Links m d) (R : Matrix m) (hop : Fin m → Fin m → Fin d)

def accounts : Prop :=
  (∀ e, (R.up (E.src e)).testBit (E.dst e).val=true) ∧
   ∀ i j : Fin m, (R.up i).testBit j.val=true →
     let e := hop i j
     let t := E.dst e
     E.src e=i ∧ i < t ∧ (t=j ∨ (R.up t).testBit j.val=true)

include hop in
theorem trace (w : E.accounts R hop) {f} (h : E.Valid f)
    (i j : Fin m) (b : R.strict i j) (x : f i=true) : f j=true := by
  obtain ⟨e,l,v⟩ := w.2 i j b
  have t := h (hop i j)
  rw [e] at t
  rcases v with s|s
  · exact s ▸ t x
  exact trace w h (E.dst (hop i j)) j s (t x)
termination_by m-i.val
decreasing_by
  have : i.val < (E.dst (hop i j)).val := l
  omega

theorem same_states (w : E.accounts R hop) (f) :
    E.Valid f ↔ OrderStates R.rel f := by
  constructor
  · intro g i j b a
    exact b.elim (fun z => z ▸ a) (fun z => E.trace R hop w g i j z a)
  exact fun g e => g _ _ (.inr (w.1 e))

end Links

namespace QuotientData
variable {h n m d : ℕ} (T : QuotientData h n m d) {A : Finset Pt}

theorem represent_both (a : T.Good) (x : Fin m) (b : Bool) :
    ∃ v, Live T.inside v ∧ T.block v=x ∧ v.1=b := by
  cases b
  · let j := T.leader x
    refine ⟨W (T.pt j false),white (T.toMesh.exists_pair a.valid j),?_,rfl⟩
    rw [block,W,a.valid.1,a.exact.1]
  exact ⟨_,(T.rep a x).1,(T.rep a x).2,rfl⟩

noncomputable def code (a : T.Good) (disk : Disk T.inside h) (cells : T.inside=(· ∈ A))
    {R : Matrix m} (law : R.legal) {hop} (eq : T.links.accounts R hop) : Coding A (Fin m) R.rel where
  label := T.block
  law := R.law law
  both x b := by
    obtain ⟨v,u,f,g⟩ := T.represent_both a x b
    rw [cells] at u
    exact ⟨_,(live_repr A v).mpr u,f,g⟩
  read X H := by
    have p := T.toMesh.physical a.valid
    obtain ⟨M,w⟩ := matchList disk p
    have y : Maximum T.patch.C X := by change Maximum T.inside X;rw [cells];exact H
    obtain ⟨f,g,t⟩ := T.read a _ (truth_legal p w y)
    refine ⟨f,(T.links.same_states R hop eq f).mp g,fun v m => ?_⟩
    have l := (live_repr A v).mp m
    rw [← cells] at l
    rw [← t v l,truth_mem]
  write f g := by
    have p := T.toMesh.physical a.valid
    obtain ⟨M,w⟩ := matchList disk p
    have s := T.write a ((T.links.same_states R hop eq f).mpr g)
    refine ⟨selected M (f ∘ T.block),?_,?_⟩
    · simpa only [Mesh.patch,cells] using selected_max p w s
    intro v y
    rw [selected_iff p w s]
    exact and_iff_right (show Live T.inside v by rw [cells];exact (live_repr A v).mp y)

end QuotientData
end Hex.Honey
