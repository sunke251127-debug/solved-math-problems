import AnnualWeights

/-! Realize each coefficient by a finite set of nonnegative vectors. Repeated weights are separate coordinates. The proof follows the recurrence defining Annual.ways. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {a b c d j n w m i k : ℕ} {L Q : List ℕ}

def bump : List ℕ → List ℕ
  | [] => []
  | i::v => (i+1)::v

theorem bump_inj : Function.Injective bump := by
  intro u v e
  cases u <;> cases v <;> simp [bump] at e ⊢
  exact e

def row (w : ℕ) (f : ℕ → Finset (List ℕ)) (n : ℕ) : Finset (List ℕ) :=
  if _ : n<w+1 then (f n).image (List.cons 0)
  else (f n).image (List.cons 0) ∪ (row w f (n-(w+1))).image bump
termination_by n
decreasing_by omega

theorem row_count (w : ℕ) (f : ℕ → Finset (List ℕ)) (n : ℕ) :
    ((row w f n).card : ℤ)=totals w (fun i => ((f i).card : ℤ)) n := by
  have inj : Function.Injective (List.cons (0:ℕ)) := by intro x y e;simpa using e
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [row,totals]
    split
    · rw [card_image_of_injective _ inj]
    have d : Disjoint ((f n).image (List.cons 0)) ((row w f (n-(w+1))).image bump) := by
      rw [disjoint_left]
      intro p s t
      obtain ⟨x,_,rfl⟩ := mem_image.mp s
      obtain ⟨y,_,e⟩ := mem_image.mp t
      cases y <;> simp [bump] at e
    rw [card_union_of_disjoint d,card_image_of_injective _ inj,
      card_image_of_injective _ bump_inj,Nat.cast_add,ih _ (by omega)]

theorem row_nil (w : ℕ) (f : ℕ → Finset (List ℕ)) (n : ℕ) :
    [] ∉ row w f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [row]
    split
    · simp
    intro s
    have t := (mem_union.mp s).resolve_left (by simp)
    obtain ⟨x,e,g⟩ := mem_image.mp t
    cases x with
    | nil => exact ih _ (by omega) e
    | cons i u => contradiction

theorem row_mem (w : ℕ) (f : ℕ → Finset (List ℕ)) (i n : ℕ) (L : List ℕ) :
    i::L ∈ row w f n ↔ (w+1)*i≤n ∧ L ∈ f (n-(w+1)*i) := by
  induction i generalizing n with
  | zero =>
    rw [row]
    split
    · simp
    have s : 0::L ∉ (row w f (n-(w+1))).image bump := by
      intro u
      obtain ⟨v,_,a⟩ := mem_image.mp u
      cases v <;> simp [bump] at a
    simp [s]
  | succ i ih =>
    rw [row,Nat.mul_succ]
    split
    · simp [show ¬(w+1)*i+(w+1)≤n by omega]
    rw [mem_union,or_iff_right (by simp)]
    change bump (i::L) ∈ _ ↔ _
    simp only [mem_image,bump_inj.eq_iff,exists_eq_right]
    rw [ih,
      show n-(w+1)-((w+1)*i)=n-((w+1)*i+(w+1)) by omega]
    exact and_congr_left fun _ => by omega

def vectors (j : ℕ) : List ℕ → ℕ → Finset (List ℕ)
  | [] => fun n => if n=j then {[]} else ∅
  | w::L => row (w-1) (vectors j L)

theorem vector_count (j n : ℕ) (L : List ℕ) :
    ((vectors j L n).card : ℤ)=ways j L n := by
  induction L generalizing n with
  | nil => simp [vectors,ways];split <;> simp_all
  | cons w L ih =>
    rw [vectors,row_count,ways]
    exact congrArg (fun f => totals (w-1) f n) (funext ih)

theorem vnil : Q ∈ vectors j [] n ↔ Q=[] ∧ n=j := by
  by_cases h : n=j <;> simp [vectors,h]

theorem vzero : [] ∉ vectors j (w::L) n := row_nil _ _ _

theorem vcons : i::Q ∈ vectors j (w::L) n ↔
    (w-1+1)*i≤n ∧ Q ∈ vectors j L (n-(w-1+1)*i) := row_mem _ _ _ _ _

end Radial
end Hex.Honey
