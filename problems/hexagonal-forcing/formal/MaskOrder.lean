import CodeBits
import FrontRoot

/-! A proposed reachability matrix is checked for transitivity, irreflexivity
of its strict part, and agreement of rows with transposed rows. -/
namespace Hex.Frontier
open Finset
variable {m : ℕ} {i j : Fin m} {a b : ℕ}

structure Matrix (m : ℕ) where
  up : Fin m → ℕ
  down : Fin m → ℕ

namespace Matrix
variable (R : Matrix m) {t : Bool}

def legal : Prop :=
  (∀ i, (R.up i).testBit i.val=false) ∧
    ∀ i j, (R.up i).testBit j.val=(R.down j).testBit i.val ∧
      ((R.up i).testBit j.val=true → (R.up j &&& R.up i)=R.up j)
def strict (i j : Fin m) := (R.up i).testBit j.val=true
def rel (i j : Fin m) := i=j ∨ R.strict i j
def side (i : Fin m) (b : Bool) := if b then R.up i else R.down i

theorem strict_ne (h : R.legal) (u : R.strict i j) : i ≠ j := by
  intro v
  subst i
  exact Bool.false_ne_true ((h.1 j).symm.trans u)

theorem chain (h : R.legal) {k : Fin m} (u : R.strict i j) (v : R.strict j k) :
    R.strict i k := by
  have sub := le_bits m ((h.2 i j).2 u)
  exact at_bit.mp (sub (at_bit.mpr v : k ∈ decode m (R.up j)))

theorem law (h : R.legal) : OrderLaw R.rel := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro x y z (rfl|p) (rfl|q)
    · exact .inl rfl
    · exact .inr q
    · exact .inr p
    · exact .inr (R.chain h p q)
  intro x y u v
  exact u.elim id fun p => v.elim Eq.symm fun q => (R.strict_ne h (R.chain h p q) rfl).elim

theorem locked (h : R.legal) (t) :
    j ∈ decode m (R.side i t) ↔ lock R.rel i t j := by
  rw [at_bit,side,lock,dir]
  cases t
  · simp only [Bool.false_eq_true,if_false,← (h.2 j i).1]
    exact ⟨fun p => ⟨R.strict_ne h p,.inr p⟩,fun p => p.2.resolve_left p.1⟩
  simp only [if_true]
  exact ⟨fun p => ⟨(R.strict_ne h p).symm,.inr p⟩,fun p => p.2.resolve_left (Ne.symm p.1)⟩

def remainder (a : ℕ) (i : Fin m) (t : Bool) := omitMask a ((2^i.val) ||| R.side i t)
def keep (b : ℕ) (i : Fin m) (t : Bool) := omitMask b (R.side i t)
def rangeAt (i : Fin m) := 2^i.val ||| R.up i ||| R.down i

theorem smaller (h : R.legal) (a i t) :
    decode m (R.remainder a i t)=freed R.rel (decode m a) i t := by
  ext j
  rw [remainder,omit_bits,union_bits,single_set,mem_sdiff,mem_union,mem_singleton,R.locked h,
    free_iff,lock]
  by_cases e : j=i
  · subst j
    have u : dir R.rel i t i := (dir_law (R.law h) t).refl _
    simp [u]
  · simp [e]

open scoped Classical in
theorem still (h : R.legal) (b i t) :
    decode m (R.keep b i t)=available R.rel (decode m b) i t := by
  ext j
  rw [keep,omit_bits,mem_sdiff,R.locked h,available,mem_filter]

theorem scope (h : R.legal) :
    j ∈ decode m (R.rangeAt i) ↔ R.rel i j ∨ R.rel j i := by
  rw [rangeAt,union_bits,union_bits,single_set,mem_union,mem_union,mem_singleton,
    at_bit,at_bit,← (h.2 j i).1]
  unfold rel strict
  tauto

end Matrix
end Hex.Frontier
