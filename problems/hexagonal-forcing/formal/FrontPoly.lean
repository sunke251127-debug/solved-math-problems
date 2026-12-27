import FrontRecur
/-! Coefficient lists, with no upper cutoff on the degree. -/
namespace Hex.Frontier
abbrev Poly := List ℕ
namespace Poly

def atD : Poly → ℕ → ℕ
  | [],_ => 0
  | a::_,0 => a
  | _::t,i+1 => atD t i

def add : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def delay (p : Poly) : ℕ → Poly
  | 0 => p
  | k+1 => 0::delay p k

theorem at_add (p q : Poly) (i) : atD (add p q) i=atD p i+atD q i := by
  induction p generalizing q i with
  | nil => simp [add,atD]
  | cons a p ih =>
    cases q with
    | nil => simp [add,atD]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ n => exact ih q n

theorem at_delay (p : Poly) (k i) :
    atD (delay p k) i=shift k (atD p) i := by
  induction k generalizing i with
  | zero => simp [delay,shift]
  | succ k ih =>
    cases i with
    | zero => simp [delay,shift,atD]
    | succ i => simpa [delay,shift,atD] using ih i

theorem at_one (i) : atD [1] i=if i=0 then 1 else 0 := by
  cases i <;> simp [atD]

def total : Poly → ℕ
  | [] => 0
  | a::u => a+total u

def first : Poly → ℕ
  | [] => 0
  | a::u => if a=0 then first u+1 else 0

theorem under (p : Poly) (i) (h : i < first p) : atD p i=0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [first] at h
    split at h
    next q =>
      cases i with
      | zero => exact q
      | succ i => exact ih i (by omega)
    next => omega

theorem at_first (p : Poly) (h : 0 < total p) : 0 < atD p (first p) := by
  induction p with
  | nil => exact (lt_irrefl _ h).elim
  | cons a p ih =>
    rw [first]
    rw [total] at h
    split
    next q =>
      rw [atD]
      exact ih (by omega)
    next q => simp [atD,Nat.pos_of_ne_zero q]

end Poly
end Hex.Frontier
