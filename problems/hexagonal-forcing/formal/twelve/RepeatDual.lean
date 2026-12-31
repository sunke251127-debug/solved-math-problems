import RepeatTest

/-! A dual certificate counts differing pairs in each column. A designated triple of pairs contributes an even number in every column. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Repetition
open Pollen
variable {a : Survey} {g : ℕ → ℕ} {i j k m n d r u v : ℕ} {X Y : List ℕ} {C : List Column}

variable {B T : Pairs} {b : Duel}

def cross (g : ℕ → ℕ) (B : Pairs) :=
  ∀ b ∈ B, b.1 ∈ cases32 ∧ b.2 ∈ cases32 ∧ g b.1≠g b.2

instance (g : ℕ → ℕ) (B : Pairs) : Decidable (cross g B) := by unfold cross;infer_instance

def loadAt (a : Survey) (B : Pairs) (x : ℕ) :=
  (B.map (fun b => differs a b x)).sum

def spent (a : Survey) (B : Pairs) (X : List ℕ) := (B.map (width a X)).sum

theorem minimum (u : Safe a g d X) (t : cross g B) : B.length*d≤spent a B X := by
  induction B with
  | nil => simp [spent]
  | cons b bs ih =>
    obtain ⟨v,w,k⟩ := t b (by simp)
    have l := u _ v _ w k
    have m := ih (fun j h => t j (by simp [h]))
    rw [List.length_cons,Nat.succ_mul]
    change _≤width a X b+spent a bs X
    rw [add_comm (width a X b)]
    exact Nat.add_le_add m l

theorem spent_cons (a : Survey) (B : Pairs) (x : ℕ) (X : List ℕ) :
    spent a B (x::X)=loadAt a B x+spent a B X := by
  induction B with
  | nil => simp [spent,loadAt]
  | cons b bs ih =>
    change differs a b x+width a X b+spent a bs (x::X)=
      differs a b x+loadAt a bs x+(width a X b+spent a bs X)
    rw [ih]
    omega

theorem load_blank (t : cross g B) (l : ∀ i ∈ cases32, a i m=0) :
    loadAt a B m=0 := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨v,w,_⟩ := t b (by simp)
    change differs a b m+loadAt a bs m=0
    rw [ih (fun j y => t j (by simp [y]))]
    simp [differs,l _ v,l _ w]

structure Bound (a : Survey) (g : ℕ → ℕ) (B T : Pairs) (r k : ℕ) : Prop where
  sides : cross g B
  triangle : cross g T
  allowance : ∀ x, loadAt a B x+r*loadAt a T x≤k
  even_load : ∀ x, loadAt a T x%2=0

theorem bound (p : Desks a C) (s : cross g B) (t : cross g T)
    (w : ∀ z ∈ C, loadAt a B z.size+r*loadAt a T z.size≤k ∧ loadAt a T z.size%2=0) :
    Bound a g B T r k := by
  have l (x : ℕ) : loadAt a B x+r*loadAt a T x≤k ∧ loadAt a T x%2=0 := by
    by_cases e : ∃ z ∈ C, z.size=x
    · obtain ⟨z,y,rfl⟩ := e
      exact w z y
    simp [load_blank s (p.silent x e),load_blank t (p.silent x e)]
  exact ⟨s,t,fun x => (l x).1,fun x => (l x).2⟩

theorem spent_nil (a : Survey) (B : Pairs) : spent a B []=0 := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    change 0+spent a bs []=0
    rw [ih,zero_add]

theorem Bound.total (z : Bound a g B T r k) (X : List ℕ) :
    spent a B X+r*spent a T X≤k*X.length ∧ spent a T X%2=0 := by
  induction X with
  | nil => simp [spent_nil]
  | cons x xs ih =>
    have v := z.allowance x
    have w := z.even_load x
    rw [spent_cons,spent_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    omega

theorem Bound.dual (z : Bound a g B T r k) (u : Safe a g d X) :
    B.length*d+r*(T.length*d+(T.length*d)%2)≤k*X.length := by
  obtain ⟨f,b⟩ := z.total X
  have l := minimum u z.triangle
  have m : T.length*d+(T.length*d)%2≤spent a T X := by omega
  exact (Nat.add_le_add (minimum u z.sides) (Nat.mul_le_mul_left r m)).trans f

end Books.Sections.Policy.Repetition
end Hex.Honey
