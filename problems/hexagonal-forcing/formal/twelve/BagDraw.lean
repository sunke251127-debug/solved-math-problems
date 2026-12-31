import Deficit

/-! Small multisets from a given alphabet. There is no distinctness requirement, either for the letters or for the selections. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {α β : Type}

def heads (next : List α → List (List α)) : List α → List (List α)
  | [] => []
  | x::xs => ((next (x::xs)).map (x :: ·)) ++ heads next xs

def draw : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | n+1, xs => heads (draw n) xs

theorem rearrange [DecidableEq α] {n : ℕ} {l xs : List α}
    (c : l.length=n) (s : l ⊆ xs) :
    ∃ z ∈ draw n xs, z.Perm l := by
  induction n generalizing l xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp c]
    exact ⟨[],by simp [draw],.nil⟩
  | succ n ih =>
    rw [draw]
    induction xs with
    | nil =>
      cases l with
      | nil => simp at c
      | cons x xs => exact (List.not_mem_nil (s List.mem_cons_self)).elim
    | cons x xs step =>
      rw [heads]
      by_cases h : x ∈ l
      · obtain ⟨z,m,w⟩ := ih (l:=l.erase x) (by rw [List.length_erase_of_mem h,c];omega)
          ((List.erase_subset ..).trans s)
        exact ⟨x::z,List.mem_append_left _ (List.mem_map.mpr ⟨z,m,rfl⟩),
          (w.cons x).trans (List.perm_cons_erase h).symm⟩
      have p : l ⊆ xs := by
        intro y u
        exact (List.mem_cons.mp (s u)).resolve_left (by rintro rfl;contradiction)
      obtain ⟨z,m,w⟩ := step p
      exact ⟨z,List.mem_append_right _ m,w⟩

theorem represent (f : α → β) (xs : List α) (w : Multiset β)
    (s : ∀ b ∈ w, ∃ a ∈ xs, f a=b) :
    ∃ l : List α, l ⊆ xs ∧ (l : Multiset α).map f=w := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨a,m,rfl⟩ := s y (Multiset.mem_cons_self ..)
    obtain ⟨l,t,e⟩ := ih fun b h => s b (Multiset.mem_cons_of_mem h)
    refine ⟨a::l,List.cons_subset.mpr ⟨m,t⟩,?_⟩
    change (a ::ₘ (l : Multiset α)).map f=_
    rw [Multiset.map_cons,e]

theorem cover [DecidableEq α] (f : α → β) {xs : List α} {w : Multiset β}
    (s : ∀ b ∈ w, ∃ a ∈ xs, f a=b) :
    ∃ l ∈ draw w.card xs, (l : Multiset α).map f=w := by
  obtain ⟨l,t,e⟩ := represent f xs w s
  have c : l.length=w.card := by rw [← e,Multiset.card_map,Multiset.coe_card]
  obtain ⟨z,m,p⟩ := rearrange c t
  exact ⟨z,m,by rw [Multiset.coe_eq_coe.mpr p,e]⟩

theorem collect [DecidableEq α] {xs : List α} {w : Multiset α}
    (s : ∀ a ∈ w, a ∈ xs) :
    ∃ l ∈ draw w.card xs, (l : Multiset α)=w := by
  obtain ⟨l,m,e⟩ := cover (xs:=xs) (w:=w) id fun b h => ⟨b,s b h,rfl⟩
  exact ⟨l,m,by simpa using e⟩

end Hex.Honey.Books
