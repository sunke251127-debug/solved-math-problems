import FrameBook

/-! Choose a given number of distinct list entries, given injectivity of their images in a multiset. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

variable {α β : Type}

def choices : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => ((choices n xs).map (x :: ·)) ++ choices (n+1) xs

theorem subselection [DecidableEq α] {l xs : List α}
    (c : l.length=n) (s : l ⊆ xs) (d : l.Nodup) :
    ∃ z ∈ choices n xs, z.Perm l := by
  induction xs generalizing n l with
  | nil =>
    cases l with
    | nil =>
      rw [← c]
      exact ⟨[],by simp [choices],.nil⟩
    | cons x xs => exact (List.not_mem_nil (s List.mem_cons_self)).elim
  | cons x xs ih =>
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff.mp c]
      exact ⟨[],by simp [choices],.nil⟩
    | succ n =>
      rw [choices]
      by_cases h : x ∈ l
      · have e : l.erase x ⊆ xs := by
          intro y b
          have m := s (List.erase_subset b)
          exact (List.mem_cons.mp m).resolve_left (by rintro rfl; exact d.not_mem_erase b)
        obtain ⟨z,m,w⟩ := ih (n:=n) (l:=l.erase x)
          (by rw [List.length_erase_of_mem h,c];omega) e (d.erase x)
        exact ⟨x::z,List.mem_append_left _ (List.mem_map.mpr ⟨z,m,rfl⟩),
          (w.cons x).trans (List.perm_cons_erase h).symm⟩
      have p : l ⊆ xs := by
        intro y b
        exact (List.mem_cons.mp (s b)).resolve_left (by rintro rfl;contradiction)
      obtain ⟨z,m,w⟩ := ih c p d
      exact ⟨z,List.mem_append_right _ m,w⟩

theorem collect_unique [DecidableEq α] (f : α → β) {xs : List α} {u : Multiset β}
    (d : u.Nodup) (s : ∀ b ∈ u, ∃ a ∈ xs, f a=b) :
    ∃ l ∈ choices u.card xs, (l : Multiset α).map f=u := by
  obtain ⟨l,t,e⟩ := represent f xs u s
  have c : l.length=u.card := by rw [← e,Multiset.card_map,Multiset.coe_card]
  rw [← e,Multiset.map_coe,Multiset.coe_nodup] at d
  obtain ⟨z,m,p⟩ := subselection c t (List.Nodup.of_map f d)
  exact ⟨z,m,by rw [Multiset.coe_eq_coe.mpr p,e]⟩

end Estuary

end Hex.Honey.Books
