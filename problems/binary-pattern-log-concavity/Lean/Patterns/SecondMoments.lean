import Patterns.SecondExpansion

/-!
# The two cost moments in the count recursion

The monomer alternatives add each of 1, ..., p once to the cost.
A dimer adds p. Translating cost Y by h changes the square by
2hY + h², so no derivative of a generating function is needed.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Eventual Finset

def singles (p : ℝ) := p*(p+1)/2
def squares (p : ℝ) := p*(p+1)*(2*p+1)/6

/-- The weighted total of Y², before dividing by the mass. -/
def costSq {Z : ℝ} (m : Model Z) : ℕ → ℝ
  | 0 => 0
  | 1 => squares m.p
  | i+2 => m.p * costSq m (i+1) + 2*singles m.p * cost m (i+1) +
      squares m.p * mass m (i+1) + m.z *
      (costSq m i + 2*m.p * cost m i + m.p^2 * mass m i)

/-- Sum of the pair products among a, ..., a+s−1. -/
def pairs (s : ℕ) (a : ℝ) :=
  (s:ℝ)*((s:ℝ)-1)/2 * (a^2+((s:ℝ)-1)*a+(3*(s:ℝ)^2-7*s+2)/12)

theorem pairs_step (s : ℕ) (a : ℝ) :
    pairs (s+1) a = pairs s a + offsetSum s a * (a+s) := by
  unfold pairs offsetSum
  push_cast
  ring

def first (s : ℕ) (a m c : ℝ) := offsetSum s a * m + s*c

def second (s : ℕ) (a m c e : ℝ) :=
  pairs s a * m + (s:ℝ)*((s:ℝ)-1)*((a+((s:ℝ)-1)/2)*c+e/2)

def CountExpansion (f : ℕ → ℝ) (s : ℕ) (a m c e : ℝ) :=
  Expands f m (first s a m c) (second s a m c e)

namespace CountExpansion

variable {f g : ℕ → ℝ} {s : ℕ} {a m c e m' c' e' : ℝ}

theorem translate {h : ℝ} (hf : CountExpansion f s (a+h) m c e) :
    CountExpansion f s a m (c+h*m) (e+2*h*c+h^2*m) := by
  unfold CountExpansion first second pairs offsetSum at hf ⊢
  convert hf using 1 <;> ring

theorem add (hf : CountExpansion f s a m c e) (hg : CountExpansion g s a m' c' e') :
    CountExpansion (fun n => f n + g n) s a (m+m') (c+c') (e+e') := by
  unfold CountExpansion first second at hf hg ⊢
  convert hf.add hg using 1 <;> ring

theorem smul (hf : CountExpansion f s a m c e) (v : ℝ) :
    CountExpansion (fun n => v*f n) s a (v*m) (v*c) (v*e) := by
  unfold CountExpansion first second at hf ⊢
  convert hf.smul v using 1 <;> ring

theorem monomers (p : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ i : ℕ, CountExpansion (F i) s (a+((i:ℝ)+1)) m c e) :
    CountExpansion (fun n => ∑ i ∈ range p, F i n) s a
      (p*m) (p*c + singles p*m) (p*e + 2*singles p*c + squares p*m) := by
  induction p with
  | zero =>
    simpa [CountExpansion,first,second,singles,squares] using Expands.const 0
  | succ p ih =>
    have h := ih.add (hF p).translate
    simp only [sum_range_succ,singles,squares]
    unfold singles squares at h
    push_cast
    convert h using 1 <;> ring

end CountExpansion
end Patterns.Weighted.Second
