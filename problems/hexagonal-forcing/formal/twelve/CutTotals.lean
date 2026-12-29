import CutFields

/-! The statistic counts area and terminal incidences by the number of original cells on the terminal side. A private terminal contributes one two-cell side. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

def Holds (D : World) (i : D.Area) (t : D.Gate) (m : ℕ) :=
  ∃ U V, D.IsCut i t U V ∧ (D.sectionCells U V).card=m

noncomputable def tally (D : World) (m : ℕ) :=
  ∑ t, ∑ i ∈ D.adjacentAreas t, if Holds D i t m then 1 else 0

def hit (m z : ℕ) := if z+2=m then 1 else 0

def inside (g : Sheet) (m : ℕ) (s : Stub) := ((shares g s).map (hit m)).sum

def working (g : Sheet) (L : Ledger) (m : ℕ) :=
  (20-L.length)*hit m 0+(L.map fun s => ((given g s).map (hit m)).sum).sum

theorem tally_sum (a : Optimal D.A 10) {f : D.Area → D.Gate → ℕ}
    (u : D.SideFlow f) (m : ℕ) :
    tally D m=∑ t, ∑ i ∈ D.adjacentAreas t, hit m (f i t) := by
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro i r
  have v : Holds D i t m ↔ f i t+2=m := by
    constructor
    · rintro ⟨U,V,s,y⟩
      exact (u.card (by decide) a r s).symm.trans y
    intro h
    obtain ⟨U,V,b⟩ := D.tree_cut r
    exact ⟨U,V,b,(u.card (by decide) a r b).trans h⟩
  simp only [hit,v]

theorem private_count (a : Optimal D.A 10) (P : Numbering D w)
    (r : stack L=actualBook P) : ((univ : Finset D.Gate) \ both D).card=20-L.length := by
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.side_totals (by decide) l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have h := congrArg Multiset.card r
  simp only [stack,actualBook,Multiset.card_map,Multiset.coe_card,← card_def] at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,z,← h]

theorem private_one (a : Optimal D.A 10) (P : Numbering D w) (g : Sheet)
    (b : t ∉ both D) (m : ℕ) :
    (∑ i ∈ D.adjacentAreas t, hit m (estimate P g i t))=hit m 0 := by
  letI : Nonempty D.Area := Fintype.card_pos_iff.mp (by
    have e := how_many D a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    omega)
  have l := D.area_pos t
  have x := mt (mem_both a).mpr b
  have e : (D.adjacentAreas t).card=1 := by rw [D.area_card];omega
  simp [estimate,b,e]

end Sections
end Hex.Honey.Books
