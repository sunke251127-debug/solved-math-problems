import SizeAlphabet

/-! A terminal is a list of incident area numbers, each paired with its debit 1 minus the incidence weight. Only shared terminals are recorded. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Entry := ℕ × ℕ
abbrev Strip := List Entry
abbrev Ledger := List Strip
abbrev Stub := Multiset Entry

def stripKey (s : Strip) : Stub := (s : Multiset Entry)

def stack (L : Ledger) := (L : Multiset Strip).map stripKey

theorem stack_append (A B : Ledger) : stack (A++B)=stack A+stack B := by
  rw [stack,← Multiset.coe_add,Multiset.map_add]
  rfl

def okay (x y : ℕ) : Prop :=
  (x=5 → 1≤y) ∧ (2≤y → x=5)

instance instOkay (x y : ℕ) : Decidable (okay x y) := by
  unfold okay
  infer_instance

def letters (w : List ℕ) : List Entry :=
  (List.range w.length).flatMap fun i =>
    ([0,1,2].filter fun y => decide (okay (w[i]?.getD 0) y)).map (fun y => (i,y))

def permitted (w : List ℕ) (m : ℕ) (s : Strip) : Prop :=
  (s.map Prod.fst).Nodup ∧ (s.map Prod.snd).sum+1=m ∧
  (m=3 → ∃ e ∈ s, w[e.1]?.getD 0 ∈ [1,6,13])

instance instPermitted (w : List ℕ) (m : ℕ) (s : Strip) :
    Decidable (permitted w m s) := by
  unfold permitted
  infer_instance

def alphabet (w : List ℕ) (m : ℕ) : Ledger :=
  (draw m (letters w)).filter fun s => decide (permitted w m s)

def runs (w : List ℕ) (n : ℕ) : List Ledger :=
  draw (w.length-1-2*n) (alphabet w 2)

def triples (w : List ℕ) (n : ℕ) : List Ledger :=
  draw n (alphabet w 3)

def allBooks (w : List ℕ) (n : ℕ) : List Ledger :=
  (triples w n).flatMap fun t => (runs w n).map fun l => t ++ l

theorem cards_stack (L : Ledger) : (stack L).card=L.length := by
  rw [stack,Multiset.card_map,Multiset.coe_card]

theorem mem_stack {s : Stub} {L : Ledger} : s ∈ stack L ↔ ∃ e ∈ L, stripKey e=s := by
  rw [stack,Multiset.mem_map]
  simp only [Multiset.mem_coe]

end Hex.Honey.Books
