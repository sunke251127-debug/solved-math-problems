import SpectrumCheck
import HigherMoment

/-! Verified entries and lists of pairwise noncongruent optima.
This file separates the lower bound on the number of classes from
the independent obligation of coverage. -/
namespace Hex.Honey.Grow
open Finset Frontier
variable {k n h : ℕ}

structure Entry where
  cells : List Pt
  poly : Poly
  key : ℤ

def Entry.Valid (r : Entry) (k : ℕ) : Prop :=
  Optimal r.cells.toFinset k ∧ moment6 r.cells.toFinset=r.key ∧
    Report r.cells (H k) r.poly

theorem entry_of {L : List Pt} {p : Poly} {z : ℤ} (m : Report L h p)
    (a : 3 ≤ k) (b : (35*k-14)/4=h) (f : Poly.first p=k) (d : moment6 L.toFinset=z) :
    Entry.Valid ⟨L,p,z⟩ k := by
  have e := ((main_result.2.2 _ a).1).trans b
  exact ⟨m.best e.symm f,d,e.symm ▸ m⟩

abbrev Shelf := List Entry
def Checked (L : Shelf) (k : ℕ) := ∀ r ∈ L, r.Valid k

theorem Checked.cons {r : Entry} {T : Shelf} (h : r.Valid k) (t : Checked T k) :
    Checked (r::T) k := by
  intro a b
  rcases List.mem_cons.mp b with rfl|e
  · exact h
  exact t a e

theorem Checked.nil (k : ℕ) : Checked [] k := by simp [Checked]

theorem Checked.add {L T : Shelf} (h : Checked L k) (t : Checked T k) :
    Checked (L ++ T) k := by
  intro a b
  exact (List.mem_append.mp b).elim (h a) (t a)

structure Witnesses (T : Shelf) (k n : ℕ) : Prop where
  size : T.length=n
  each : Checked T k
  distinct : (T.map Entry.key).Nodup

variable {T : Shelf}

theorem Witnesses.sep (a : Witnesses T k n) (i j : Fin T.length)
    (g : Congruent (T.get i).cells.toFinset (T.get j).cells.toFinset) : i=j := by
  have m := (a.each _ (List.get_mem T i)).2.1
  have e := (a.each _ (List.get_mem T j)).2.1
  have v := m.symm.trans (g.moment.trans e)
  apply Fin.ext
  apply (a.distinct.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
  simpa using v

def AtLeast (k n : ℕ) := ∃ f : Fin n → Finset Pt, (∀ i, Optimal (f i) k) ∧
    ∀ i j, Congruent (f i) (f j) → i=j

theorem Witnesses.count (a : Witnesses T k n) : AtLeast k n := by
  rw [← a.size]
  exact ⟨fun i => (T.get i).cells.toFinset,
    fun i => (a.each _ (List.get_mem T i)).1,a.sep⟩

def stock (T : Shelf) := T.map Entry.cells

theorem Witnesses.complete (a : Witnesses T k n)
    (c : ∀ A, Optimal A k → Within (stock T) A) : Catalogue (stock T) k n := by
  have valid : ∀ L ∈ stock T, Optimal L.toFinset k := by
    intro L m
    obtain ⟨r,u,rfl⟩ := List.mem_map.mp m
    exact (a.each _ u).1
  refine ⟨by rw [stock,List.length_map,a.size],valid,fun A => ⟨fun b => ?_,?_⟩⟩
  · obtain ⟨L,t,g⟩ := c A b
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
    refine ⟨i,g,fun j h => ?_⟩
    apply Fin.ext
    have y := a.sep ⟨j.val,by simpa [stock] using j.isLt⟩
      ⟨i.val,by simpa [stock] using i.isLt⟩ (by simpa [stock] using h.trans g.symm)
    exact congrArg (@Fin.val T.length) y
  rintro ⟨i,s,_⟩
  exact s.convey (valid _ (List.get_mem _ _))

end Hex.Honey.Grow
