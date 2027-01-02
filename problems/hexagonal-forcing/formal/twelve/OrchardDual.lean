import SkeletonDomain

/-! A two-colour covering certificate. A forbidden set is wholly present or all the omissions of a sufficient menu are absent. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Orchard
open Sections Estuary Estuary.Lagoon Canopy Skeleton
variable {S T : Set ℕ} {l w domain : List ℕ} {book : ℕ → List Capsule}
  {s : Finset ℕ} {b : Bool} {n m : ℕ} {X Y : Tests}

def Includes (S : Set ℕ) (X : Tests) : Prop := ∃ l ∈ X, ∀ k ∈ l, k ∈ S

def drop (k : ℕ) (X : Tests) : Tests := X.map (fun l => l.filter (· != k))

def pivot (X : Tests) : ℕ := (X.headD []).headD 0

def branch : ℕ → Tests → Tests → Bool
  | 0, U, V => U.contains [] || V.contains []
  | n+1, U, V =>
    if U.contains [] || V.contains [] then true else
    branch n (drop (pivot U) U) (Sections.remove V (pivot U)) &&
    branch n (Sections.remove U (pivot U)) (drop (pivot U) V)

theorem vacuous (h : (X.contains [] || Y.contains []) = true) :
    Includes S X ∨ Includes Sᶜ Y := by
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with h|h
  · exact Or.inl ⟨[],h,by simp⟩
  exact Or.inr ⟨[],h,by simp⟩

theorem restore (h : k ∈ S) (v : Includes S (drop k X)) : Includes S X := by
  obtain ⟨l,p,t⟩ := v
  obtain ⟨u,f,rfl⟩ := List.mem_map.mp p
  refine ⟨u,f,fun i m => ?_⟩
  by_cases g : i=k
  · exact g.symm ▸ h
  exact t i (List.mem_filter.mpr ⟨m,by simp [g]⟩)

theorem retain (v : Includes S (Sections.remove X k)) : Includes S X := by
  obtain ⟨l,p,t⟩ := v
  exact ⟨l,(List.mem_filter.mp p).1,t⟩

theorem union (g : branch n X Y=true) : Includes S X ∨ Includes Sᶜ Y := by
  induction n generalizing X Y with
  | zero => exact vacuous g
  | succ n ih =>
    rw [branch] at g
    split at g
    · exact vacuous (by assumption)
    simp only [Bool.and_eq_true] at g
    by_cases e : pivot X ∈ S
    · exact (ih g.1).imp (restore e) retain
    exact (ih g.2).imp retain (restore (show pivot X ∈ Sᶜ from e))

end Orchard

end Hex.Honey.Books
