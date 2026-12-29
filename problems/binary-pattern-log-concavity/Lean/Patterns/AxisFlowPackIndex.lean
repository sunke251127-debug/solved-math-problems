import Patterns.AxisFlowPackSign

/-!
# Four exponents in mixed radix

Only the first three coordinates need a radix. The last coordinate
is the quotient that remains after reading the first three. The
index is additive, and it can be decoded on any bounded box.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

abbrev Powers := ℕ × ℕ × ℕ × ℕ
abbrev FourVars := ℝ × ℝ × ℝ × ℝ

def index (d u : Powers) : ℕ :=
  u.1 + (d.1+1)*(u.2.1 + (d.2.1+1)*(u.2.2.1 + (d.2.2.1+1)*u.2.2.2))

def unpack (d : Powers) (i : ℕ) : Powers :=
  let j := i/(d.1+1)
  let l := j/(d.2.1+1)
  (i%(d.1+1),j%(d.2.1+1),l%(d.2.2.1+1),l/(d.2.2.1+1))

def monomial (x : FourVars) (u : Powers) : ℝ :=
  x.1^u.1 * x.2.1^u.2.1 * x.2.2.1^u.2.2.1 * x.2.2.2^u.2.2.2

theorem monomial_nonneg {x : FourVars} (hx : 0 ≤ x) (u : Powers) :
    0 ≤ monomial x u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  change 0 ≤ x.1 at h₁
  change 0 ≤ x.2.1 at h₂
  change 0 ≤ x.2.2.1 at h₃
  change 0 ≤ x.2.2.2 at h₄
  unfold monomial
  positivity

theorem monomial_add (x : FourVars) (u v : Powers) :
    monomial x (u+v) = monomial x u * monomial x v := by
  simp only [monomial,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem index_add (d u v : Powers) : index d (u+v) = index d u + index d v := by
  simp only [index,Prod.fst_add,Prod.snd_add]
  ring

theorem index_le {u v : Powers} (h : u ≤ v) (d : Powers) : index d u ≤ index d v :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.1
    (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.2.1 (Nat.mul_le_mul_left _ h.2.2.2)))))

theorem unpack_index {u d : Powers} (h : u ≤ d) : unpack d (index d u) = u := by
  have h₁ : u.1 < d.1+1 := Nat.lt_succ_of_le h.1
  have h₂ : u.2.1 < d.2.1+1 := Nat.lt_succ_of_le h.2.1
  have h₃ : u.2.2.1 < d.2.2.1+1 := Nat.lt_succ_of_le h.2.2.1
  simp only [index,unpack,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂,Nat.div_eq_of_lt h₃,
    Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,Nat.mod_eq_of_lt h₃,zero_add]

end Packed

end Patterns.Weighted.AxisFlow
