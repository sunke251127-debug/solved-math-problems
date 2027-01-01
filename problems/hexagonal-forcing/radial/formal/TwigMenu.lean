import TwigTrim

/-! A finite list of permitted nonroot histograms for each small rooted arm. Exhaustion is proved separately by the independent upper bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}

def menu : ℕ → List (List ℕ)
  | 1 => [[]]
  | 2 => [[1]]
  | 3 => [[1,1],[1,2]]
  | 4 => [[1,1,1],[1,1,2],[1,1,3],[1,2,3]]
  | 5 => [[1,1,1,1],[1,1,1,2],[1,1,1,3],[1,1,1,4],[1,1,2,2],[1,1,2,3],[1,1,2,4],[1,1,3,4],[1,2,3,4]]
  | 6 => [[1,1,1,1,1],[1,1,1,1,2],[1,1,1,1,3],[1,1,1,1,4],[1,1,1,1,5],[1,1,1,2,2],[1,1,1,2,3],[1,1,1,2,4],[1,1,1,2,5],[1,1,1,3,4],[1,1,1,3,5],[1,1,1,4,5],[1,1,2,2,3],[1,1,2,2,5],[1,1,2,3,4],[1,1,2,3,5],[1,1,2,4,5],[1,1,3,4,5],[1,2,3,4,5]]
  | _ => []

def Offers (b : Bay) (m : ℕ) :=
  ∀ i, i≤m → ∀ L ∈ menu i, Permit b.port b.cells i (i ::ₘ ↑L)

def Serves (J : List Bay) (m : ℕ) :=
  ∀ i, i≤m → ∀ L ∈ menu i, Trim J i (↑L)

variable {b : Bay} {J : List Bay}

theorem Offers.down (s : Offers b n) (h : m≤n) : Offers b m :=
  fun i d => s i (d.trans h)

theorem Offers.hit (s : Offers b n) (i : ℕ) (L : List ℕ)
    (h : i≤n) (e : L ∈ menu i) : Permit b.port b.cells i (i ::ₘ ↑L) :=
  s _ h _ e

theorem Offers.single (s : Offers b n) (p : 1≤n) :
    Permit b.port b.cells 1 {1} :=
  s 1 p [] (by decide)

theorem Offers.double (s : Offers b n) (p : 2≤n) :
    Permit b.port b.cells 2 {2,1} :=
  s 2 p [1] (by decide)

theorem Serves.next (s : Serves J n)
    (q : ∀ L ∈ menu (n+1), Trim J (n+1) (↑L)) : Serves J (n+1) := by
  intro i l
  by_cases e : i=n+1
  · subst i
    exact q
  exact s i (by omega)

theorem Serves.extend (s : Serves J n) (b : Bay) : Serves (J++[b]) n := by
  intro i l L m
  obtain ⟨V,v,h⟩ := s i l L m
  have e : Request [b] [0] 0 :=
    Request.push b Request.nil
  have u := v.append e
  rw [add_zero] at u
  exact ⟨_,u,by simp [h]⟩

theorem serves_one (J : List Bay) : Serves J 1 := by
  intro i h L m
  have r : i=0 ∨ i=1 := by omega
  rcases r with rfl|rfl
  · simp [menu] at m
  simp [menu] at m
  subst L
  exact Request.blank _

end Radial
end Hex.Honey
