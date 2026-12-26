import Patterns.BoxHorner

/-!
# Three nonnegative coordinates

The variables are two distances from a length boundary and the
weight. The Boolean test is a sufficient condition for strict
positivity on the entire closed orthant.
-/

noncomputable section
namespace Patterns.Weighted.CoefficientBox

abbrev Coeff := List (List (List ℤ))
def ops := up (up (up base))

structure B where
  coeff : Coeff

namespace B

def X : B := ⟨[[],[[1]]]⟩
def Y : B := ⟨[[[],[1]]]⟩
def Z : B := ⟨[[[0,1]]]⟩

def lit (n : ℕ) : B := if n = 0 then ⟨[]⟩ else ⟨ops.int n⟩

instance (n : ℕ) : OfNat B n := ⟨lit n⟩
instance : Add B := ⟨fun a b => ⟨ops.sum a.coeff b.coeff⟩⟩
instance : Sub B := ⟨fun a b => ⟨ops.sum a.coeff (ops.mul (ops.int (-1)) b.coeff)⟩⟩
instance : Mul B := ⟨fun a b => ⟨ops.mul a.coeff b.coeff⟩⟩

def check (f : B) : Bool := ops.nn f.coeff && decide (0 < ops.const f.coeff)

def value (x y z : ℝ) (f : B) : ℝ :=
  horner x (horner y (horner z (fun n : ℤ => (n:ℝ)))) f.coeff

variable (x y z : ℝ)

theorem represents : Evaluates ops (horner x (horner y (horner z (fun n : ℤ => (n:ℝ))))) :=
  ((base_eval.lift z).lift y).lift x

theorem value_add (a b : B) : value x y z (a+b) = value x y z a + value x y z b :=
  (represents x y z).sum a.coeff b.coeff

theorem value_mul (a b : B) : value x y z (a*b) = value x y z a * value x y z b :=
  (represents x y z).mul a.coeff b.coeff

theorem value_sub (a b : B) : value x y z (a-b) = value x y z a - value x y z b := by
  let h := represents x y z
  unfold value
  change horner x (horner y (horner z (fun n : ℤ => (n:ℝ))))
    (ops.sum a.coeff (ops.mul (ops.int (-1)) b.coeff)) = _
  rw [h.sum,h.mul,h.int,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg]

theorem value_lit (n : ℕ) : value x y z (lit n) = n := by
  unfold lit
  split
  · subst n
    simp [value,horner]
  exact ((represents x y z).int n).trans (Int.cast_natCast _)

theorem value_num (n : ℕ) : value x y z (OfNat.ofNat n) = n := value_lit x y z n

theorem value_X : value x y z X = x := by simp [value,X,horner]
theorem value_Y : value x y z Y = y := by simp [value,Y,horner]
theorem value_Z : value x y z Z = z := by simp [value,Z,horner]

theorem sound (f : B) (hc : check f = true) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < value x y z f := by
  rw [check,Bool.and_eq_true] at hc
  obtain ⟨ha,hb⟩ := hc
  have hv := ((base_pos.lift hz).lift hy).lift hx
  have hn : 0 < ops.const f.coeff := of_decide_eq_true hb
  exact (Int.cast_pos.mpr hn).trans_le (hv.bounds f.coeff ha).2

end B
end Patterns.Weighted.CoefficientBox
