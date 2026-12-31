import RouteCross
import RouteTree

/-! Realization is existential over actual finite networks. The
extrema at excess zero and one and both general lower bounds. -/
namespace Screening.Layers
open Finset Seat
variable {α β γ : Type}

set_option synthInstance.maxSize 1024

def Realizes (t s n : ℕ) : Prop :=
  ∃ (σ : Type) (F : Fintype σ) (d : DecidableEq σ) (D : Net σ),
    Minimum D t ∧ (@votes σ F d D (t+s)).card = n

def Peak (t s n : ℕ) : Prop :=
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] {D : Net σ},
    Minimum D t → (votes D (t+s)).card ≤ n) ∧ Realizes t s n

theorem balanced (a b t : ℕ) (e : a+b = t) (h : a ≤ b) (k : b ≤ a+1) :
    a*b = t^2/4 := by
  subst t
  rcases show b = a ∨ b = a+1 by omega with es|es <;> subst b
  · have eq : (a+a)^2 = 4*(a*a) := by ring
    rw [eq]
    omega
  have eq : (a+(a+1))^2 = 4*(a*(a+1))+1 := by ring
  rw [eq]
  omega

theorem tree_value (t s : ℕ) :
    Realizes t s (t*(1+(s+3)^2/4)) := by
  let x := (s+3)/2
  let y := (s+4)/2-1
  have h : x + y = s+2 := by unfold x y; omega
  have val := balanced x (y+1) (s+3) (by omega) (by unfold x y; omega) (by unfold x y; omega)
  let i : Fin x := ⟨0,by unfold x; omega⟩
  let j : Fin y := ⟨0,by unfold y; omega⟩
  refine ⟨Tree3 (Fin t) (Fin x) (Fin y),inferInstance,inferInstance,tree _ _ _,?_,?_⟩
  · simpa using (tree_min (α := Fin t) i j)
  have k : Fintype.card (Fin x) + Fintype.card (Fin y) = s+2 := by simpa using h
  have u := tree_full (α := Fin t) i j k
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,val] at u
  exact u

theorem grid_value (t s : ℕ) :
    Realizes t s ((s+3)*t+s*(t^2/4)) := by
  let a := t/2
  let b := (t+1)/2
  have h : a + b = t := by unfold a b; omega
  have val := balanced a b t h (by unfold a b; omega) (by unfold a b; omega)
  have size : Fintype.card (Fin a ⊕ Fin b) = t := by simp [h]
  refine ⟨Grid (Fin a) (Fin b) s,inferInstance,inferInstance,grid _ _ s,?_,?_⟩
  · exact size ▸ grid_min (α := Fin a) (β := Fin b) s
  have u := grid_full (α := Fin a) (β := Fin b) s
  rw [size,Fintype.card_fin,Fintype.card_fin,val] at u
  exact u

theorem Realizes.maximum {t s x y : ℕ} (h : Realizes t s x) (k : Realizes t s y) :
    Realizes t s (max x y) := by
  rcases le_total x y with p|p
  · rwa [max_eq_right p]
  rwa [max_eq_left p]

theorem two_examples (t s : ℕ) :
    Realizes t s (max (t*(1+(s+3)^2/4)) ((s+3)*t+s*(t^2/4))) :=
  (tree_value t s).maximum (grid_value t s)

theorem exact_zero (t : ℕ) : Peak t 0 (3*t) := by
  refine ⟨fun {_} _ _ {_} h => h.zero,?_⟩
  simpa using grid_value t 0

theorem exact_one (t : ℕ) : Peak t 1 (max (5*t) (4*t+t^2/4)) := by
  refine ⟨fun {_} _ _ {_} h => h.one,?_⟩
  have h := two_examples t 1
  change Realizes t 1 (max (t*5) (4*t+1*(t^2/4))) at h
  rwa [mul_comm t 5,one_mul] at h

end Screening.Layers
