import SplitNeighbors
import SplitSerial

/-! An additional event ignores only exterior points adjacent to
neither the leader nor either endpoint. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}

def arena (E : Fam α) (T : Finset α) (C : Finset α → Finset α)
    (e : Finset α) (j : α) := (T ∪ patch C e ∪ nbr E j).erase j

theorem member_leader (m : j ∈ leaders E T C e x) :
    j ∈ T ∧ j ≠ x ∧ {j,x} ∉ E ∧ j ∈ C e := by
  obtain ⟨u,a⟩ := mem_inter.mp m
  obtain ⟨f,n⟩ := mem_sdiff.mp u
  exact ⟨(mem_erase.mp f).2,(mem_erase.mp f).1,by rwa [pair_comm,← adjacent],a⟩

theorem arena_cover (E : Fam α) (T : Finset α) (C : Finset α → Finset α)
    (e : Finset α) (j : α) : T.erase j ⊆ arena E T C e j :=
  erase_subset_erase _ (Subset.trans subset_union_left subset_union_left)

theorem arena_edge (w : Tests E C) (em : e ∈ E) (jc : j ∈ C e) (T : Finset α) :
    e ⊆ arena E T C e j := by
  intro y m
  have n : y ≠ j := fun u => disjoint_left.mp (w.avoid e em) m (u ▸ jc)
  exact mem_erase.mpr ⟨n,mem_union_left _ (mem_union_right _ (mem_union_left _ m))⟩

theorem arena_length (jt : j ∈ T) (e : Finset α) (C : Finset α → Finset α) (E : Fam α) :
    (arena E T C e j).card+1 ≤
      (patch C e).card+(T \ patch C e).card+(nbr E j).card := by
  have a := card_sdiff_add_card_eq_card (show patch C e ⊆ T ∪ patch C e from subset_union_right)
  have b : (T ∪ patch C e) \ patch C e = T \ patch C e := by ext; simp; tauto
  rw [b] at a
  unfold arena
  rw [card_erase_add_one (mem_union_left _ (mem_union_left _ jt))]
  exact (card_union_le _ _).trans (by omega)

theorem arena_extra (c : PairCover E T) (w : Tests E C)
    (em : e ∈ E) (eq : e = {x,y}) (m : j ∈ leaders E T C e x)
    (h : leading x y (arena E T C e j) o) :
    Extra E C j (front j o) e x y := by
  obtain ⟨_,jx,n,jc⟩ := member_leader m
  have xe : x ∈ e := by rw [eq]; simp
  have ye : y ∈ e := by rw [eq]; simp
  have xy : x ≠ y := distinct c (eq ▸ em)
  have ya := arena_edge w em jc T ye
  have yj := (mem_erase.mp ya).1
  have a := h.1 y (mem_erase.mpr ⟨xy.symm,ya⟩)
  have b (q : α) (qm : q ∈ arena E T C e j) (qx : q ≠ x) (qy : q ≠ y) :
      front j o y < front j o q := by
    have u := h.2 q (mem_erase.mpr ⟨qy,mem_erase.mpr ⟨qx,qm⟩⟩)
    simpa [front,yj,(mem_erase.mp qm).1] using u
  refine ⟨eq,jc,⟨by simp [front,jx.symm],by simpa [front,jx.symm,yj] using a⟩,n,?_,?_⟩
  · intro q qc qj
    have qa : q ∈ arena E T C e j :=
      mem_erase.mpr ⟨qj,mem_union_left _ (mem_union_right _ (mem_union_right _ qc))⟩
    exact b q qa (fun u => disjoint_left.mp (w.avoid _ em) xe (u ▸ qc))
      (fun u => disjoint_left.mp (w.avoid _ em) ye (u ▸ qc))
  · intro q z
    by_cases qy : q=y
    · exact qy ▸ le_rfl
    have qa : q ∈ arena E T C e j :=
      mem_erase.mpr ⟨(distinct c z).symm,mem_union_right _ (adjacent.mpr z)⟩
    exact (b q qa (fun u => n (u ▸ z)) qy).le

theorem arena_bound [Fintype α] (c : PairCover E T) (w : Tests E C)
    (em : e ∈ E) (eq : e = {x,y}) (m : j ∈ leaders E T C e x) :
    let R := T.erase j
    let A := arena E T C e j
    rate R x * (rate (step R x) y / size (step R x) (A.erase x)) / size R A ≤
      avg R (univ.erase j) (fun o => signal E C e (some x) j (front j o)) := by
  have jc := (member_leader m).2.2.2
  have a := arena_edge w em jc T
  have u : arena E T C e j ⊆ univ.erase j :=
    erase_subset_erase _ (subset_univ _)
  have xy : x ≠ y := distinct c (eq ▸ em)
  dsimp only
  rw [← serial_formula (arena_cover E T C e j) u (a (by rw [eq];simp)) (a (by rw [eq];simp)) xy]
  apply mono
  intro o
  by_cases h : leading x y (arena E T C e j) o
  · have claim : Claim E C j (front j o) e (some x) :=
      ⟨em,y,arena_extra c w em eq m h⟩
    unfold signal
    rw [hit_yes claim]
    exact hit_le _
  · unfold serial
    rw [hit_no h]
    exact hit_nonneg _

end Screening.Split.Ordering
