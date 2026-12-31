import InteriorLabel
import ZoneLists

/-! Recover seven actual components from sixty cells. Each cell has one labelled corner strictly between two other labels. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

namespace Census16
variable {D : World} {L : List Pt} {R : Matrix m} {f : V → Fin m}

abbrev Seven := Fin 7
abbrev Marked (m : ℕ) := Pt × I × Fin m × Fin m
abbrev Groups (m : ℕ) := Seven → List (Marked m)
def pts (G : Groups m) (i : Seven) := (G i).map Prod.fst
def ids : List Seven := [0,1,2,3,4,5,6]

theorem ids_sum (z : Seven → ℕ) : (ids.map z).sum=∑ i,z i := by
  have d : ids.Nodup := by decide
  have e : ids.toFinset=univ := by
    ext i
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact (show ∀ j : Seven, j ∈ ids by decide) i
  rw [← List.sum_toFinset _ d,e]

def GroupsCheck (G : Groups m) (L : List Pt) (R : Matrix m) (f : V → Fin m) :=
  (ids.map fun i => (pts G i).length).sum=60 ∧
  (∀ i, pts G i ≠ [] ∧ (pts G i).Nodup ∧ peels (pts G i)=true) ∧
  (∀ i j, i≠j → ∀ p ∈ pts G i, p ∉ pts G j) ∧
  ∀ i, ∀ x ∈ G i, x.1 ∈ L ∧
    (R.up x.2.2.1).testBit (f (corner x.1 x.2.1)).val=true ∧
    (R.up (f (corner x.1 x.2.1))).testBit x.2.2.2.val=true

variable {G : Groups m}

theorem inside_groups (a : Optimal D.A 16) (l : R.legal)
    (C : Coding D.A (Fin m) R.rel) (d : C.label=f) (e : D.A=L.toFinset)
    (t : GroupsCheck G L R f) :
    ∃ z : Seven ≃ D.Area, ∀ i, (z i).val=(pts G i).toFinset := by
  obtain ⟨n,g,b,k⟩ := t
  have y := D.rest_size (n:=3) (by decide) a
  obtain ⟨r,h,_⟩ := D.unique_gap (n:=3) a
  have j := (D.one_root (n:=3) (by decide) a h).2.1
  apply zones_by_sum (fun i => (pts G i).toFinset)
  · intro i p s
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp s)
    obtain ⟨v,w,o⟩ := k i x u
    rw [← d] at w o
    exact World.open_cell C l (by rw [e];exact List.mem_toFinset.mpr v) x.2.1
      x.2.2.1 x.2.2.2 w o
  · exact fun i => peels_linked (g i).2.2
  · intro i
    obtain ⟨p,w⟩ := List.exists_mem_of_ne_nil _ (g i).1
    exact ⟨p,List.mem_toFinset.mpr w⟩
  · intro i q o
    exact disjoint_left.mpr fun p u v =>
      b i q o p (List.mem_toFinset.mp u) (List.mem_toFinset.mp v)
  · simp only [List.toFinset_card_of_nodup (g _).2.1]
    rw [ids_sum] at n
    exact n.trans y.symm
  · rw [Fintype.card_fin]
    exact j.symm

end Census16

end Hex.Honey
