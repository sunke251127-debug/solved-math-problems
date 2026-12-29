import FrameRelabel
import TreeIntrinsic

/-! An intrinsic key for a graph with a chosen perfect matching. The next lemmas will remove that choice. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

theorem map_sizes {α β γ : Type} (s : Finset α) (t : Finset β)
    (f : α → β) (g : α → γ) (h : β → γ)
    (a : ∀ i ∈ s, f i ∈ t) (d : Function.Injective f)
    (b : ∀ j ∈ t, ∃ i ∈ s, f i=j) (e : ∀ i ∈ s, g i=h (f i)) :
    s.val.map g=t.val.map h := by
  have w : (∑ i ∈ s, ({g i} : Multiset γ))=∑ j ∈ t, ({h j} : Multiset γ) :=
    sum_bij (fun i _ => f i) a (fun _ _ _ _ l => d l)
      (fun j h => by obtain ⟨i,v,p⟩ := b j h;exact ⟨i,v,p⟩)
      (fun i m => congrArg (fun z => ({z} : Multiset γ)) (e i m))
  change (s.val.map (fun i => ({g i} : Multiset γ))).sum =
      (t.val.map (fun j => ({h j} : Multiset γ))).sum at w
  have c (x : Multiset γ) := Multiset.sum_map_singleton x
  have l := c (s.val.map g)
  have r := c (t.val.map h)
  rw [Multiset.map_map] at l r
  exact l.symm.trans (w.trans r)

noncomputable def dataAt (D : World) (i : D.Area) := (i.val.card,(D.joint i).card)

noncomputable def profiles (D : World) := univ.val.map (dataAt D)

def HasLeaf (D : World) : Prop :=
  ∃ i j : D.Area, D.AdjArea i j ∧ i.val.card=5 ∧ j.val.card=10 ∧ (D.joint j).card=1

noncomputable def intrinsic (D : World) : Fingerprint := (profiles D,decide (HasLeaf D))

theorem profiles_read {L : Ledger} (a : Optimal D.A 10) (b : stack L=actualBook P) :
    profiles D=(decorated w L : Multiset (ℕ × ℕ)) := by
  have e := map_sizes univ (range w.length) P.idx (dataAt D)
    (fun i => (atSize w i, degree i L)) (fun i _ => mem_range.mpr (P.loc i)) P.inj
    (fun j m => by
      obtain ⟨i,rfl⟩ := P.full j (mem_range.mp m)
      exact ⟨i,mem_univ _,rfl⟩)
    (fun i _ => by simp only [dataAt,P.cell,degree_read P a b])
  rw [decorated,← Multiset.map_coe]
  exact e

end Hex.Honey.Books
