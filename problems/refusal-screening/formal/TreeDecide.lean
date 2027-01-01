import TreeRounds

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type}

inductive Strategy (ι : Type)
  | done
  | ask (D : Test ι) (yes no : Strategy ι)

def height : Strategy ι → ℕ
  | .done => 0
  | .ask _ l r => max (height l) (height r) + 1

def bounded (b : ℕ) : Strategy ι → Prop
  | .done => True
  | .ask D l r => cost D ≤ b ∧ bounded b l ∧ bounded b r

def together : Strategy ι → State ι → State ι → Prop
  | .done, _, _ => True
  | .ask D l r, x, y =>
    (hit D x ∧ hit D y ∧ together l x y) ∨
    (¬hit D x ∧ ¬hit D y ∧ together r x y)

def solves (p : Strategy ι) (U : Finset (State ι)) :=
  ∀ x ∈ U, ∀ y ∈ U, together p x y → x=y

theorem history_bound (p : Strategy ι) {U : Finset (State ι)} (h : solves p U) :
    U.card ≤ 2^height p := by
  induction p generalizing U with
  | done => exact card_le_one.mpr fun _ hx _ hy => h _ hx _ hy trivial
  | ask D l r a b =>
    have left : solves l (U.filter (hit D)) := by
      intro x hx y hy g
      obtain ⟨v,j⟩ := mem_filter.mp hx
      obtain ⟨u,k⟩ := mem_filter.mp hy
      exact h x v y u (.inl ⟨j,k,g⟩)
    have right : solves r (U.filter fun z => ¬hit D z) := by
      intro x hx y hy g
      obtain ⟨v,j⟩ := mem_filter.mp hx
      obtain ⟨u,k⟩ := mem_filter.mp hy
      exact h x v y u (.inr ⟨j,k,g⟩)
    have j := (a left).trans (Nat.pow_le_pow_right (by decide : 0<2)
      (le_max_left _ (height r)))
    have k := (b right).trans (Nat.pow_le_pow_right (by decide : 0<2)
      (le_max_right (height l) _))
    have s := card_filter_add_card_filter_not (s:=U) (hit D)
    rw [height,Nat.pow_succ]
    omega

noncomputable def used : Strategy ι → Finset (Test ι)
  | .done => ∅
  | .ask D l r => insert D (used l ∪ used r)

theorem used_valid {b : ℕ} (p : Strategy ι) (h : bounded b p) :
    legal (used p) b := by
  induction p with
  | done => simp [legal,used]
  | ask D l r a c =>
    obtain ⟨v,u,t⟩ := h
    intro E he
    rw [used,mem_insert,mem_union] at he
    rcases he with rfl|j|k
    · exact v
    · exact a u E j
    exact c t E k

theorem used_history (p : Strategy ι) (x y : State ι) (h : agrees (used p) x y) :
    together p x y := by
  induction p with
  | done => trivial
  | ask D l r a c =>
    rw [used] at h
    have q := h D (mem_insert_self _ _)
    by_cases v : hit D x
    · exact .inl ⟨v,q.mp v,a (fun E he => h E (mem_insert_of_mem (mem_union_left _ he)))⟩
    exact .inr ⟨v,mt q.mpr v,c (fun E he => h E (mem_insert_of_mem (mem_union_right _ he)))⟩

variable [Fintype ι] [DecidableEq ι]

theorem strategy_lower (p : Strategy ι) (h : solves p univ) :
    Fintype.card ι+1 ≤ height p := by
  have n := history_bound p h
  rw [card_univ,state_count] at n
  exact to_power _ _ n

theorem impossible {b : ℕ} (p : Strategy ι) (h : solves p univ) (u : bounded b p)
    (j : b < 2*Fintype.card ι+2) : False :=
  too_small (used_valid p u) j (fun x y v =>
    h x (mem_univ _) y (mem_univ _) (used_history p x y v))

end Screening.TreeTests
