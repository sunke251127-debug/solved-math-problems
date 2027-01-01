import TreeReach

namespace Screening.TreeTests
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exact_tradeoff (w : ℕ) (h : w ≤ Fintype.card ι) :
    let b := 2*Fintype.card ι+2+w
    (∃ A : Finset (Test ι), learns A ∧ legal A b ∧
      A.card = Fintype.card ι+2^(Fintype.card ι-w) ∧
      ∀ B : Finset (Test ι), learns B → legal B b → A.card ≤ B.card) ∧
    (∃ A : Finset (Test ι), ∃ B : (A → Bool) → Finset (Test ι),
      two A B b (Fintype.card ι+1)) ∧
    (∀ {A : Finset (Test ι)} {B : (A → Bool) → Finset (Test ι)} {q : ℕ},
      two A B b q → Fintype.card ι+1 ≤ q) ∧
    (∃ p : Strategy ι, solves p univ ∧ bounded b p ∧ height p = Fintype.card ι+1 ∧
      ∀ t : Strategy ι, solves t univ → height p ≤ height t) := by
  dsimp only
  exact ⟨single_exact h,⟨_,_,two_upper (by omega)⟩,fun v => two_lower v,
    adaptive_exact (by omega)⟩

theorem maximal_gap (m : ℕ) :
    (∃ A : Finset (Test (Fin m)), ∃ B : (A → Bool) → Finset (Test (Fin m)),
      two A B (2*m+2) (m+1)) ∧
    (∀ F : Finset (Test (Fin m)), legal F (2*m+2) → learns F → m+2^m ≤ F.card) ∧
    (∀ {α : Type} {A : Finset (Test α)} {B : (A → Bool) → Finset (Test α)} {b : ℕ},
      two A B b (m+1) → ∃ F : Finset (Test α), legal F b ∧ learns F ∧ F.card ≤ m+2^m) := by
  constructor
  · have z := two_upper (ι:=Fin m) (b:=2*m+2) (by simp)
    rw [Fintype.card_fin] at z
    exact ⟨_,_,z⟩
  constructor
  · intro F u g
    have e := single_lower (w:=0) g (Nat.zero_le _) (by simpa using u)
    simpa using e
  intro α A B b v
  exact flatten v (by omega)

end Screening.TreeTests
