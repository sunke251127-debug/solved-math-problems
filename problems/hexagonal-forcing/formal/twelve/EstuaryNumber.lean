import EstuaryDraw

/-! Every optimal graph admits a numbering respecting both the area sizes and the fees. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

variable {p : Roll}

def measure (p : Roll) (i : ℕ) := (p[i]?.getD (0,0)).2

def widths (p : Roll) := p.map Prod.fst

def Assigned (P : Numbering D (widths p)) : Prop :=
  ∀ i, measure p (P.idx i)=D.fee i

theorem arranged (e : (p : Multiset Tag)=pool D) :
    ∃ P : Numbering D (widths p), Assigned P := by
  obtain ⟨xs,b,rfl⟩ := align (s:=(univ : Finset D.Area).val)
    (l:=p) (tab D) e.symm
  have d := List.nodup_iff_injective_get.mp
    (Multiset.coe_nodup.mp (b.symm ▸ (univ : Finset D.Area).nodup))
  have f (i : D.Area) : i ∈ xs := Multiset.mem_coe.mp (b.symm ▸
    (show i ∈ (univ : Finset D.Area).val from mem_univ i))
  choose r j using fun i => List.mem_iff_get.mp (f i)
  have t (i) : (r i).val < (xs.map (tab D)).length := by
    rw [List.length_map]
    exact (r i).isLt
  have u (i) : (r i).val < (widths (xs.map (tab D))).length := by
    rw [widths,List.length_map]
    exact t i
  let P : Numbering D (widths (xs.map (tab D))) :=
    { idx := fun i => (r i).val
      inj := by
        intro a c h
        have z : r a=r c := Fin.ext h
        rw [← j a,z,j]
      loc := u
      full := by
        intro k h
        rw [widths,List.length_map,List.length_map] at h
        let v : Fin xs.length := ⟨k,h⟩
        exact ⟨xs.get v,congrArg Fin.val (d (j (xs.get v)))⟩
      cell := by
        intro i
        rw [atSize,widths,List.getElem?_map,List.getElem?_eq_getElem (t i),List.getElem_map]
        exact congrArg (fun z => (tab D z).1) (j i) }
  refine ⟨P,?_⟩
  intro i
  change measure _ (r i).val=_
  rw [measure,List.getElem?_eq_getElem (t i),List.getElem_map]
  exact congrArg (fun z => (tab D z).2) (j i)

theorem lengths (e : (p : Multiset Tag)=pool D) :
    p.length=Fintype.card D.Area := by
  rw [← Multiset.coe_card,e,pool,Multiset.card_map,← card_def,card_univ]

theorem values (e : (p : Multiset Tag)=pool D) :
    (widths p : Multiset ℕ)=sizesOf D := by
  rw [widths,← Multiset.map_coe,e,pool,Multiset.map_map]
  rfl

theorem size_test (hk : 3≤k) (a : Optimal D.A k) (e : (p : Multiset Tag)=pool D) :
    matchesSize k p := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have y := (D.side_totals hk l z).1
  have u := D.total_ends
  have s := values e
  unfold widths at s
  rw [matchesSize,added D s ports,added D s defect,lengths e]
  constructor
  · have j (i) := (labels D hk a i).2.1
    simp_rw [j]
    omega
  have j (i) := (labels D hk a i).2.2
  simp_rw [j]
  exact D.count_areas hk l z

end Estuary

end Hex.Honey.Books
