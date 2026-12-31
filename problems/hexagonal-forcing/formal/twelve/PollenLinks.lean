import PollenPrice

/-! Local tests on four answer slots. The lower bound charges only these slots, so no range assumption about the answers is needed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}

abbrev Ledger := ℕ → Price

def down (B : Ledger) (z : Column) (q j : ℕ) : Price := B (address z q j)

def high (f : ℕ → Price) :=
  max (max (f 0).height (f 1).height) (max (f 2).height (f 3).height)

def addFour (f : ℕ → ℕ) := f 0+f 1+f 2+f 3

def Pays (w : Price) (p : Scale) (mass m : ℕ) (child : ℕ → Price) :=
  w.height+w.delay p m ≤ high child+1 ∧
  w.free+w.fee p m ≤ mass+addFour (fun i => (child i).free) ∧
  (high child<w.height →
    w.tight+w.fee p m ≤ mass+addFour (fun i => (child i).charge (w.height-1))) ∧
  (high child≤w.height →
    w.extra+w.fee p m ≤ mass+addFour (fun i => (child i).charge w.height))

instance (w : Price) (p : Scale) (mass m : ℕ) (child : ℕ → Price) :
    Decidable (Pays w p mass m child) := by unfold Pays;infer_instance

theorem add_le {g r : ℕ → ℕ} (l : ∀ i, i<4 → g i≤r i) : addFour g≤addFour r :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l _ (by decide)) (l _ (by decide)))
    (l _ (by decide))) (l _ (by decide))

theorem Pays.first {w : Price} {child : ℕ → Price} {cost : ℕ → ℕ}
    (c : Pays w p n m child) (y : 1≤h)
    (v : ∀ i, i<4 → (child i).Meets (h-1) (cost i))
    (b : n+addFour cost≤s) : w.First p m h s := by
  have d : high child≤h-1 :=
    max_le (max_le (v 0 (by decide)).1 (v 1 (by decide)).1)
      (max_le (v 2 (by decide)).1 (v 3 (by decide)).1)
  rcases c with ⟨t,e,f,g⟩
  refine ⟨by omega,e.trans ((Nat.add_le_add_left (add_le ?_) _).trans b),
    fun l => (f (by omega)).trans ((Nat.add_le_add_left (add_le ?_) _).trans b),
    fun l => (g (by omega)).trans ((Nat.add_le_add_left (add_le ?_) _).trans b)⟩
  · exact fun i t => (v i t).2.1
  · exact fun i t => (v i t).charge_le (by omega)
  exact fun i t => (v i t).charge_le (by omega)

def Move (p : Scale) (B : Ledger) (w : Price) (z : Column) (q n : ℕ) :=
    (∀ j ∈ range 4, (down B z q j).bits=(w.bits &&& z.code j)) ∧
    Pays w p n z.size (down B z q)

instance (p : Scale) (B : Ledger) (w : Price) (z : Column) (q n : ℕ) :
    Decidable (Move p B w z q n) := by unfold Move;infer_instance

def Silent (w : Price) :=
  w.height=0 ∧ w.free=0 ∧ w.tight=0 ∧ w.extra=0 ∧ w.bits≠4294967295

instance (w : Price) : Decidable (Silent w) := by unfold Silent;infer_instance

def Mixed (p : Scale) (w : Price) (i j : ℕ) :=
  i ∈ active w.bits ∧ j ∈ active w.bits ∧ p.label i ≠ p.label j

instance (p : Scale) (w : Price) (i j : ℕ) :
    Decidable (Mixed p w i j) := by unfold Mixed;infer_instance

def Verified (p : Scale) (B : Ledger) (C : List Column) (i q : ℕ) :=
  let w := B i
  let n := mass p (active w.bits)
  Silent w ∨ (Mixed p w ((q >>> 768)%32) ((q >>> 773)%32) ∧ 1≤n ∧
    ∀ z ∈ C, Move p B w z q n)

instance (p : Scale) (B : Ledger) (C : List Column) (i q : ℕ) :
    Decidable (Verified p B C i q) := by
  unfold Verified
  dsimp only
  infer_instance

end Books.Sections.Policy.Pollen
end Hex.Honey
