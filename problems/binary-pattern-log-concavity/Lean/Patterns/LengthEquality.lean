import Patterns.LengthGeometric

/-! Rigidity in the number of parts, including finite upper
cutoffs. The middle coefficient must be positive. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s n : ℕ}

private theorem unit_pos (hs : 1 ≤ s) (hn : s ≤ n) : 0 < parts unitPart s n := by
  rw [unit_formula hs (by omega)]
  exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)

private theorem from_normalized (hs : 1 ≤ s) (hn : s+2 ≤ n)
    (hp : 0 < parts m (s+1) n)
    (he : normalized m n s * normalized m n (s+2) = normalized m n (s+1)^2) :
    ((s:ℝ)+1)*(1-parts m s n*parts m (s+2) n/parts m (s+1) n^2) =
      (n:ℝ)/((n:ℝ)-s) := by
  rw [← unit_sharp hs (by omega : s < n)]
  have hu (k : ℕ) (hl : 1 ≤ k) :
      normalized m n k = parts m k n / parts unitPart k n := by
    rw [unit_formula hl (by omega)]
    rfl
  rw [hu _ hs,hu (s+2) (by omega),hu (s+1) (by omega)] at he
  have h₁ := unit_pos hs (by omega : s ≤ n)
  have h₂ := unit_pos (by omega : 1 ≤ s+1) (by omega : s+1 ≤ n)
  have h₃ := unit_pos (by omega) hn
  field_simp at he
  congr 2
  field_simp
  linarith only [he]

theorem Kernel.parts_equality_iff (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+2 ≤ n) (hp : 0 < parts m (s+1) n) :
    ((s:ℝ)+1)*(1-parts m s n*parts m (s+2) n/parts m (s+1) n^2) =
      (n:ℝ)/((n:ℝ)-s) ↔ GeometricThrough m (n+1-s) := by
  constructor
  · exact fun he => by_contra fun hf => (hm.parts_strict h hs hn hp hf).ne' he
  · exact fun hg => from_normalized hs hn hp (hg.equality hm h hs hn le_rfl)

theorem Kernel.ultra_equality_iff (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+2 ≤ n) (hp : 0 < parts m (s+1) n) :
    normalized m n s * normalized m n (s+2) = normalized m n (s+1)^2 ↔
      GeometricThrough m (n+1-s) :=
  ⟨fun he => (hm.parts_equality_iff h hs hn hp).mp (from_normalized hs hn hp he),
    fun hg => hg.equality hm h hs hn le_rfl⟩

end Patterns.Length
