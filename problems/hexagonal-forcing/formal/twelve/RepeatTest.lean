import PollenCodes

/-! Fixed tests with repetitions. Every read, including a repeated read, contributes at most one to the distance. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

abbrev Duel := ℕ × ℕ
abbrev Pairs := List Duel

def differs (a : Survey) (b : Duel) (x : ℕ) := if a b.1 x=a b.2 x then 0 else 1

def width (a : Survey) (X : List ℕ) (b : Duel) := (X.map (differs a b)).sum

def Safe (a : Survey) (g : ℕ → ℕ) (d : ℕ) (X : List ℕ) :=
  ∀ i ∈ cases32, ∀ j ∈ cases32, g i ≠ g j → d≤width a X (i,j)

instance (a : Survey) (g : ℕ → ℕ) (d : ℕ) (X : List ℕ) :
    Decidable (Safe a g d X) := by unfold Safe;infer_instance

def Realized (a : Survey) (g : ℕ → ℕ) (d n : ℕ) :=
  ∃ X : List ℕ, X.length=n ∧ Safe a g d X

def Best (a : Survey) (g : ℕ → ℕ) (d n : ℕ) :=
  Realized a g d n ∧ ∀ X, Safe a g d X → n≤X.length

theorem zero (a : Survey) (g : ℕ → ℕ) : Realized a g 0 0 :=
  ⟨[],rfl,fun _ _ _ _ _ => Nat.zero_le _⟩

theorem Realized.add (x : Realized a g d n) (y : Realized a g r m) :
    Realized a g (d+r) (n+m) := by
  obtain ⟨X,e,u⟩ := x
  obtain ⟨Y,t,v⟩ := y
  refine ⟨X++Y,by rw [List.length_append,e,t],?_⟩
  intro i p j q k
  simp only [width,List.map_append,List.sum_append]
  exact Nat.add_le_add (u _ p _ q k) (v _ p _ q k)

theorem Realized.times (x : Realized a g d n) (r : ℕ) : Realized a g (d*r) (n*r) := by
  induction r with
  | zero => simpa using zero a g
  | succ r ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.add x

theorem repeatOne (x : Realized a g 1 n) : Realized a g d (n*d) := by
  simpa using x.times d

theorem repeatTwo (x : Realized a g 1 n) (y : Realized a g 2 m) :
    Realized a g d (m*(d/2)+n*(d%2)) := by
  have e := (y.times (d/2)).add (x.times (d%2))
  rw [show 2*(d/2)+1*(d%2)=d by omega] at e
  exact e

def price (d : ℕ) :=
  19*(d/4)+(if d%4=0 then 0 else if d%4=1 then 6 else if d%4=2 then 10 else 15)

theorem repeatFour (x : Realized a g 1 6) (y : Realized a g 2 10)
    (z : Realized a g 3 15) (u : Realized a g 4 19) : Realized a g d (price d) := by
  have w := u.times (d/4)
  unfold price
  split_ifs
  · rw [add_zero]
    rw [show 4*(d/4)=d by omega] at w
    exact w
  · have v := w.add x
    rw [show 4*(d/4)+1=d by omega] at v
    exact v
  · have v := w.add y
    rw [show 4*(d/4)+2=d by omega] at v
    exact v
  have v := w.add z
  rw [show 4*(d/4)+3=d by omega] at v
  exact v

end Books.Sections.Policy.Repetition
end Hex.Honey
