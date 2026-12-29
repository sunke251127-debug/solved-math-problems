import CutSix
import CutSeven
import CutEight

/-! Resolving the weighted tree can be tested on two asymmetric systems alone. Every failure has such a witness. No enumeration of all geometries enters these statements. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable {s : Finset ℕ}

def ResolvesPlain (s : Finset ℕ) :=
  ∀ ⦃D E : World⦄, Optimal D.A 10 → Optimal E.A 10 →
    Asymmetric D.A → Asymmetric E.A →
    (∀ m ∈ s, tally D m=tally E m) → CommonTree D E

theorem plain_iff : ResolvesPlain s ↔ Resolves s := by
  refine ⟨fun r D E a b eq => ?_,fun r _ _ a b _ _ => r a b⟩
  obtain ⟨x,p,h⟩ := exhibit_entry a
  obtain ⟨y,q,l⟩ := exhibit_entry b
  obtain ⟨U,j,c⟩ := asymmetric_world h.2.1
  obtain ⟨V,k,d⟩ := asymmetric_world l.2.1
  have t := r (D:=U) (E:=V) j.1 k.1 c d (by
    intro m w
    have z := eq m w
    rw [entry_tally p h,entry_tally q l] at z
    rw [entry_tally p j,entry_tally q k,z])
  exact (same_tree_iff h l).mpr ((same_tree_iff j k).mp t)

theorem indistinguishable (r : ¬Resolves s) :
    ∃ D E : World, Optimal D.A 10 ∧ Optimal E.A 10 ∧
      Asymmetric D.A ∧ Asymmetric E.A ∧ (∀ m ∈ s, tally D m=tally E m) ∧
      ¬CommonTree D E ∧ ¬Congruent D.A E.A := by
  rw [← plain_iff,ResolvesPlain] at r
  push Not at r
  obtain ⟨D,E,a,b,p,q,t,w⟩ := r
  exact ⟨D,E,a,b,p,q,t,w,fun e => w (tree_is_intrinsic a b e)⟩

theorem resolving_small : (Resolves s ∧ s.card≤6) ↔
    s.card=6 ∧ ∃ l ∈ Six.choices, s=l.toFinset := by
  rw [← Six.optimal]
  simp [Avoids,Six.banned]

theorem resolving_public : (Resolves s ∧ 2 ∉ s ∧ s.card≤8) ↔
    s.card=8 ∧ ∃ l ∈ Eight.choices, s=l.toFinset := by
  rw [← Eight.optimal]
  have w : Avoids s Eight.banned ↔ 2 ∉ s := by
    simp [Avoids,Eight.banned]
  rw [w]

theorem resolving_restricted : (Resolves s ∧ Avoids s [20,46,55,59,72,81] ∧ s.card≤7) ↔
    s.card=7 ∧ ∃ l ∈ Seven.choices, s=l.toFinset := Seven.optimal s

theorem six_lower (r : Resolves s) : 6≤s.card := by
  by_contra! w
  have := (resolving_small.mp ⟨r,w.le⟩).1
  omega

end Sections
end Hex.Honey.Books
