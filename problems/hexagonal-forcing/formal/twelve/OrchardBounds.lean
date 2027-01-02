import OrchardCheck
import CanopyLibrary

/-! Eight indices give a universal upper bound for either convention. Abstract minimal obstructions certify examples where every proper subset is easier. -/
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

open Canopy.Recovery

theorem raise (h : Budget b S n) (e : n≤m) : Budget b S m := by
  obtain ⟨s,z,r⟩ := h
  exact ⟨s,z,r.trans e⟩

theorem easy (a : Survey atlasAt Recovery.domain) (h : Admitted S) : Budget b S 8 := by
  let z : Choice := ([],[2,20,24,29,37,46,59,72])
  have q : Accept b atlasAt Recovery.domain 8 z := by
    unfold z
    cases b <;> decide +kernel
  have w : Available atlasAt (keep Recovery.domain z.1) :=
    fun k j => a.atlas k ((a.list k).mp (List.mem_filter.mp j).1)
  apply restrict _ (accept z q w)
  intro k j
  exact List.mem_filter.mpr ⟨(a.list k).mpr (h j),by simp [z]⟩

theorem barrier (v : ℕ) (q : Budget b S (v+1)) (p : ¬Budget b S v) :
    IsLeast {i | Budget b S i} (v+1) := by
  refine ⟨q,?_⟩
  intro j h
  exact Nat.lt_of_not_ge fun e => p (raise h e)

def Hit (l : List ℕ) (Y : Tests) := ∃ w ∈ Y, ∀ k ∈ w, k ∈ l

def Strict (l : List ℕ) (X : Tests) :=
  l ∈ X ∧ ∀ w ∈ X, (∀ k ∈ w, k ∈ l) → ∀ k ∈ l, k ∈ w

instance (l X) : Decidable (Strict l X) := by
  unfold Strict
  infer_instance

instance (l Y) : Decidable (Hit l Y) := by
  unfold Hit
  infer_instance

def Example (b : Bool) (S : Set ℕ) (n : ℕ) :=
  IsLeast {i | Budget b S i} (n+1) ∧ ∀ T : Set ℕ, T ⊂ S → Budget b T n

theorem sharp (h : Admitted (Members l)) (p : Strict l X) (q : ¬Hit l Y)
    (v : ∀ T, Admitted T → (Budget b T n ↔ Avoid T X))
    (u : Budget b (Members l) (n+1) ↔ Avoid (Members l) Y) :
    Example b (Members l) n := by
  refine ⟨barrier n (u.mpr q) (fun s => (v _ h).mp s ⟨l,p.1,fun _ m => m⟩),?_⟩
  intro T g
  apply (v T (fun {_} j => h (g.1 j))).mpr
  rintro ⟨w,z,c⟩
  exact g.2 (fun {k} j => c k (p.2 w z (fun i t => g.1 (c i t)) k j))

theorem allowed (d : ∀ k ∈ l, k ∈ Recovery.domain) : Admitted (Members l) :=
  fun {k} v => (membership k).mp (d k v)

end Orchard

end Hex.Honey.Books
