import RoomAreaTen
import ClosedCells
import SevenGroups

/-! A certificate of the partition into nonterminal areas. The total cannot be too large by the closed-cell certificate, or too small by the marked corners. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}

abbrev Patches (n m : ℕ) := Fin n → List (Census16.Marked m)
def cells (G : Patches n m) (i : Fin n) : List Pt := (G i).map Prod.fst

def Tagged (G : Patches n m) (L U : List Pt) (R : Matrix m) (f : V → Fin m) :=
  U.length=38+2*n ∧ U.Nodup ∧ (∀ p ∈ U, p ∈ L ∧ ClosedCell R f p) ∧
  (List.ofFn fun i => (cells G i).length).sum+2*n=46 ∧
  (∀ i, cells G i ≠ [] ∧ (cells G i).Nodup ∧ peels (cells G i)=true) ∧
  (∀ i j, i≠j → ∀ p ∈ cells G i, p ∉ cells G j) ∧
  ∀ i, ∀ x ∈ G i, x.1 ∈ L ∧
    ((R.up x.2.2.1).testBit (f (corner x.1 x.2.1)).val=true ∧
     (R.up (f (corner x.1 x.2.1))).testBit x.2.2.2.val=true ∨
     f (corner x.1 x.2.1)≠f (corner x.1 0))

variable {G : Patches n m} {U : List Pt}

theorem sum_finite (g : Fin n → ℕ) : (List.ofFn g).sum=∑ i,g i := by
  rw [List.ofFn_eq_map,← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]

theorem get_zones (a : Optimal D.A 10) (l : R.legal)
    (C : Coding D.A (Fin m) R.rel) (d : C.label=f) (e : D.A=L.toFinset)
    (t : Tagged G L U R f) :
    ∃ z : Fin n ≃ D.Area, ∀ i, (z i).val=(cells G i).toFinset := by
  obtain ⟨u,v,y,g,b,w,k⟩ := t
  have locked : U.toFinset ⊆ D.terminals.all := by
    intro p m
    obtain ⟨x,t⟩ := y p (List.mem_toFinset.mp m)
    exact locked_cell C l (by rw [e];exact List.mem_toFinset.mpr x) (d.symm ▸ t)
  have inside (i) : (cells G i).toFinset ⊆ D.rest := by
    intro p h
    obtain ⟨x,s,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨q,h⟩ := k i x s
    rw [← d] at h
    have m : x.1 ∈ D.A := by rw [e];exact List.mem_toFinset.mpr q
    rcases h with ⟨o,b⟩|r
    · exact World.open_cell C l m x.2.1 x.2.2.1 x.2.2.2 o b
    exact World.bare_cell C m (has_corner ..) (has_corner ..) r
  have sep (i j) (r : i≠j) : Disjoint (cells G i).toFinset (cells G j).toFinset :=
    disjoint_left.mpr fun p x y => w i j r p (List.mem_toFinset.mp x) (List.mem_toFinset.mp y)
  have h : (univ.biUnion (fun i => (cells G i).toFinset)) ⊆ D.rest := by
    intro p m
    obtain ⟨i,_,z⟩ := mem_biUnion.mp m
    exact inside i z
  have p := card_le_card h
  rw [card_biUnion (fun i _ j _ r => sep i j r)] at p
  have m : (∑ i,(cells G i).toFinset.card)+2*n=46 := by
    simp only [List.toFinset_card_of_nodup (b _).2.1]
    rwa [sum_finite] at g
  obtain ⟨c,f⟩ := room_bounds a locked (by rwa [List.toFinset_card_of_nodup v]) (by omega)
  apply zones_by_sum (fun i => (cells G i).toFinset) inside _ _ sep
    (Nat.add_right_cancel (m.trans c.symm))
    (by rw [Fintype.card_fin];exact f.symm)
  · exact fun i => peels_linked (b i).2.2
  intro i
  obtain ⟨p,w⟩ := List.exists_mem_of_ne_nil _ (b i).1
  exact ⟨p,List.mem_toFinset.mpr w⟩

end Hex.Honey.Books
