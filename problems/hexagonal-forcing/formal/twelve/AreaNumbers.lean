import WidthBooks

/-! An index for each area of an enumerated multiset. Repeated sizes do not identify distinct areas. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

open scoped Classical

theorem align {α β : Type} (g : α → β) {s : Multiset α} {l : List β}
    (e : s.map g=(l : Multiset β)) :
    ∃ xs : List α, (xs : Multiset α)=s ∧ xs.map g=l := by
  induction l generalizing s with
  | nil =>
    have h := congrArg Multiset.card e
    simp only [Multiset.card_map,Multiset.coe_card,List.length_nil] at h
    exact ⟨[],by rw [Multiset.card_eq_zero.mp h];rfl,rfl⟩
  | cons b l ih =>
    obtain ⟨a,h,rfl,t⟩ := (Multiset.map_eq_cons g s (l : Multiset β) b).mpr e
    obtain ⟨xs,v,rfl⟩ := ih t
    refine ⟨a::xs,?_,rfl⟩
    change a ::ₘ (xs : Multiset α)=s
    rw [v,Multiset.cons_erase h]

def atSize (w : List ℕ) (i : ℕ) := w[i]?.getD 0

structure Numbering (D : World) (w : List ℕ) where
  idx : D.Area → ℕ
  inj : Function.Injective idx
  loc : ∀ i, idx i < w.length
  full : ∀ j < w.length, ∃ i, idx i=j
  cell : ∀ i, atSize w (idx i)=i.val.card

variable {D : World} {w : List ℕ}

theorem numbered (h : (w : Multiset ℕ)=sizesOf D) :
    Nonempty (Numbering D w) := by
  obtain ⟨xs,e,rfl⟩ := align (s:=(univ : Finset D.Area).val)
    (l:=w) (fun i : D.Area => i.val.card) h.symm
  have d := List.nodup_iff_injective_get.mp
    (Multiset.coe_nodup.mp (e.symm ▸ (univ : Finset D.Area).nodup))
  have f (i : D.Area) : i ∈ xs := Multiset.mem_coe.mp (e.symm ▸
    (show i ∈ (univ : Finset D.Area).val from mem_univ i))
  choose r j using fun i => List.mem_iff_get.mp (f i)
  refine ⟨⟨fun i => (r i).val,?_,?_,?_,?_⟩⟩
  · intro a b h
    have t : r a=r b := Fin.ext h
    rw [← j a,t,j]
  · intro i
    rw [List.length_map]
    exact (r i).isLt
  · intro p t
    rw [List.length_map] at t
    let u : Fin xs.length := ⟨p,t⟩
    refine ⟨xs.get u,?_⟩
    exact congrArg Fin.val (d (j (xs.get u)))
  intro i
  have t : (r i).val < (xs.map (fun x => x.val.card)).length := by
    rw [List.length_map]
    exact (r i).isLt
  rw [atSize,List.getElem?_eq_getElem t,List.getElem_map]
  exact congrArg (fun x : D.Area => x.val.card) (j i)

theorem enumerate_areas (D : World) (a : Optimal D.A 10) :
    ∃ w ∈ shapeRows, Nonempty (Numbering D w) := by
  obtain ⟨w,m,h⟩ := exact_sizes D a
  exact ⟨w,m,numbered h⟩

end Hex.Honey.Books
