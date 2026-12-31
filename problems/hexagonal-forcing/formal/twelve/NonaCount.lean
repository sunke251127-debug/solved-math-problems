import NonaMap
import NonaBoard
import Sandwich
import ClassCount

/-! From a checked list of short keys to a catalogue for a subclass
of area minimizers. No injectivity of the key on arbitrary shapes
is assumed. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
variable {k n m : ℕ} {L T : Stock} {a : List ℤ} {z : Buck 6}
  {P : Finset Pt → Prop}

def CountsClasses (P : Finset Pt → Prop) (n : ℕ) :=
  ∃ f : Fin n → Finset Pt, Represents P f

theorem CountsClasses.unique (h : CountsClasses P n) (u : CountsClasses P m) : n=m := by
  have step {n m} (h : CountsClasses P n) (u : CountsClasses P m) : n≤m := by
    obtain ⟨f,r,b⟩ := h
    obtain ⟨g,_,v⟩ := u
    choose p q using fun i => ((v _).mp (r i)).exists
    have j : Function.Injective p := by
      intro i j e
      have d := q i
      rw [e] at d
      exact ((b _).mp (r j)).unique (d.symm.trans (q j)) (Congruent.refl _)
    simpa using Fintype.card_le_of_injective p j
  exact le_antisymm (step h u) (step u h)

theorem Tagged.classified (h : Tagged L a k) (d : a.Nodup) (e : a.length=n)
    (u : ∀ B ∈ L, P B.toFinset)
    (s : ∀ {A B}, Congruent A B → P A → P B)
    (c : ∀ A, P A → Within L A) :
    L.length=n ∧ Represents P (fun i : Fin L.length => (L.get i).toFinset) := by
  have nd : (L.map shortKey).Nodup := h.key.symm ▸ d
  refine ⟨by rwa [← h.key,List.length_map] at e,separated_complete s
    (fun i => u _ (List.get_mem _ i)) ?_ ?_⟩
  · intro i j p
    have q : shortKey (L.get i)=shortKey (L.get j) := by
      rw [short_exact (h.valid _ (List.get_mem _ i)).2,short_exact (h.valid _ (List.get_mem _ j)).2]
      exact congrArg Nat.cast p.short
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  intro A x
  obtain ⟨B,m,y⟩ := c A x
  obtain ⟨i,rfl⟩ := List.get_of_mem m
  exact ⟨i,y⟩

def TripleOptimum (k : ℕ) (A : Finset Pt) := Optimal A k ∧ HasTriple A

theorem PivotBook.catalogue (h : PivotBook L k a z n) (b : Buck.distinct 6 z)
    (hk : 3≤k) (c : ∀ A, Optimal A k → HasTriple A → Within L A) :
    L.length=n ∧ Represents (TripleOptimum k) (fun i : Fin L.length => (L.get i).toFinset) :=
  h.chart.classified (Buck.check h.route b) h.size (fun _ v => (h.triple _ v).1)
    (fun p t => ⟨p.convey t.1,p.keeps_triple hk t.1 t.2⟩)
    (fun A t => c A t.1 t.2)

theorem CountsClasses.lower (a : CountsClasses (TripleOptimum k) n) : n≤N k := by
  obtain ⟨f,u,v⟩ := a
  exact N_iff.mpr ⟨f,fun i => (u i).1,fun i j p =>
    ((v _).mp (u j)).unique p (Congruent.refl _)⟩

end Hex.Honey.Grow
