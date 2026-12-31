import CutObserve

/-! A finite transversal search with an explicit budget. It suffices to return some subset of each possible selection. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

abbrev Tests := List (List ℕ)

def Meets (s : Finset ℕ) (L : Tests) : Prop := ∀ e ∈ L, ∃ m ∈ e, m ∈ s

def remove (L : Tests) (m : ℕ) := L.filter (fun e => !(e.contains m))

def search : ℕ → Tests → Tests
  | _, [] => [[]]
  | 0, _::_ => []
  | n+1, e::es => e.flatMap (fun m => (search n (remove es m)).map (m :: ·))

variable {s : Finset ℕ} {es : Tests} {e : List ℕ} {n : ℕ}

theorem erase_meets (h : Meets s (e::es)) (m : ℕ) :
    Meets (s.erase m) (remove es m) := by
  intro f v
  simp [remove] at v
  obtain ⟨i,r,q⟩ := h f (List.mem_cons_of_mem _ v.1)
  exact ⟨i,r,mem_erase.mpr ⟨fun e => v.2 (e ▸ r),q⟩⟩

theorem search_complete (h : Meets s es) (b : s.card≤n) :
    ∃ u ∈ search n es, u.toFinset ⊆ s := by
  induction n generalizing s es with
  | zero =>
    cases es with
    | nil => exact ⟨[],by simp [search],by simp⟩
    | cons e f =>
      obtain ⟨i,_,p⟩ := h e (by simp)
      have := card_pos.mpr ⟨i,p⟩
      omega
  | succ n ih =>
    cases es with
    | nil => exact ⟨[],by simp [search],by simp⟩
    | cons e f =>
      obtain ⟨i,r,p⟩ := h e (by simp)
      obtain ⟨u,m,t⟩ := ih (erase_meets h i) (by rw [card_erase_of_mem p];omega)
      refine ⟨i::u,?_,?_⟩
      · rw [search,List.mem_flatMap]
        exact ⟨i,r,List.mem_map.mpr ⟨u,m,rfl⟩⟩
      rw [List.toFinset_cons]
      exact insert_subset p (t.trans (erase_subset _ _))

end Sections
end Hex.Honey.Books
