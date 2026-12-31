import PollenModel

/-! A row certifies an unrestricted lower bound and two more budgets indexed by the available height. A penalty of one records the admissible first questions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}

structure Price where
  bits : ℕ
  height : ℕ
  free : ℕ
  tight : ℕ
  extra : ℕ

namespace Price

def charge (w : Price) (h : ℕ) : ℕ :=
  if h≤w.height then w.tight else if h≤w.height+1 then w.extra else w.free

def Meets (w : Price) (h cost : ℕ) :=
  w.height≤h ∧ w.free≤cost ∧ (h≤w.height → w.tight≤cost) ∧ (h≤w.height+1 → w.extra≤cost)

def delay (w : Price) (p : Scale) (m : ℕ) : ℕ :=
  if w.bits=4294967295 ∧ m ∉ p.starts then 1 else 0

def fee (w : Price) (p : Scale) (m : ℕ) : ℕ :=
  if w.bits=4294967295 ∧ m ≠ p.best then 1 else 0

def First (w : Price) (p : Scale) (m h cost : ℕ) :=
  w.height+w.delay p m≤h ∧ w.free+w.fee p m≤cost ∧
    (h≤w.height → w.tight+w.fee p m≤cost) ∧
    (h≤w.height+1 → w.extra+w.fee p m≤cost)

variable {w : Price}

theorem First.meets (r : w.First p m h n) : w.Meets h n :=
  ⟨(Nat.le_add_right ..).trans r.1,(Nat.le_add_right ..).trans r.2.1,
   fun l => (Nat.le_add_right ..).trans (r.2.2.1 l),
   fun l => (Nat.le_add_right ..).trans (r.2.2.2 l)⟩

theorem Meets.charge_le (v : w.Meets h n) (l : h≤e) : w.charge e≤n := by
  unfold charge
  split
  next r => exact v.2.2.1 (l.trans r)
  split
  next r => exact v.2.2.2 (l.trans r)
  exact v.2.1

theorem Meets.waste (v : w.Meets (h-1) n) (y : 1≤h) (t : 1≤q) :
    w.First p m h (q+n) := by
  have u : w.delay p m≤1 := by unfold delay;split <;> decide
  have r : w.fee p m≤1 := by unfold fee;split <;> decide
  rcases v with ⟨a,b,c,d⟩
  refine ⟨by omega,by omega,fun e => ?_,fun e => ?_⟩
  · have := c (by omega)
    omega
  have := d (by omega)
  omega

end Price

end Books.Sections.Policy.Pollen
end Hex.Honey
