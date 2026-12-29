import ChargeWords
import AreaNumbers

/-! Executable local filters on a list of weighted terminals. A pair must have an exit to a third area. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

def markAt (f : ℕ → ℕ) (p : ℕ) (x : Entry) := if x.1=p then f x.2 else 0

def contribution (f : ℕ → ℕ) (p : ℕ) (b : Stub) := (b.map (markAt f p)).sum

def field (f : ℕ → ℕ) (p : ℕ) (L : Ledger) :=
  (L.map fun s => (s.map (markAt f p)).sum).sum

def degree (p : ℕ) (L : Ledger) := field (fun _ => 1) p L
def cost (p : ℕ) (L : Ledger) := field id p L

theorem field_key (f : ℕ → ℕ) (p : ℕ) (L : Ledger) :
    field f p L=((stack L).map (contribution f p)).sum := by
  simp [field,stack,contribution,stripKey,Function.comp_def]

def row (x d y : ℕ) : Prop :=
  1≤d ∧ d≤ports x ∧ (x=5 → 2≤d) ∧ (x=1 → d=2 → 2≤y) ∧
  (y+ports x)%2=0 ∧ 6≤y+ports x+4*defect x

instance instRow (x d y : ℕ) : Decidable (row x d y) := by unfold row;infer_instance

def accepts (w : List ℕ) (L : Ledger) :=
  (List.range w.length).all fun i => decide (row (atSize w i) (degree i L) (cost i L))

def adjacent (u v : Strip) :=
  (v.map Prod.fst).any (fun i => (u.map Prod.fst).contains i) &&
  (v.map Prod.fst).any (fun i => ! (u.map Prod.fst).contains i)

def exits (L : Ledger) :=
  L.all fun s => s.length != 2 || L.any (adjacent s)

def select (w : List ℕ) (L : Ledger) := accepts w L && exits L

end Hex.Honey.Books
