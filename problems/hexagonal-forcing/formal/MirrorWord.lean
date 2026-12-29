import PulseLetters

/-! Equality up to independently interchanging the two letters
at each pair of positions equidistant from the two ends. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {L W : List ℕ}

def parallel (n : ℕ) (W L : List ℕ) :=
  ∀ i, i≤n →
    (feeAt W i=feeAt L i ∧ feeAt W (n-i)=feeAt L (n-i)) ∨
    (feeAt W i=feeAt L (n-i) ∧ feeAt W (n-i)=feeAt L i)

theorem parallel_fold (n : ℕ) (u : W.sum≤3) (v : L.sum≤3) :
    parallel n W L ↔ ∀ i, i≤n → foldAt n (code W) i=foldAt n (code L) i := by
  have h (i j : ℕ) (e : code W i=code L j) : feeAt W i=feeAt L j :=
    amount_inj ((fee_bound W i).trans u) ((fee_bound L j).trans v) e
  constructor
  · intro p i l
    unfold foldAt code
    rcases p i l with ⟨e,a⟩|⟨e,a⟩
    · rw [e,a]
    rw [e,a,add_comm]
  intro p i l
  have z := p i l
  unfold foldAt at z
  have e (W : List ℕ) (i) : letter (code W i) := (amount_data (feeAt W i)).1
  rcases letter_unique (e W i) (e W _) (e L i) (e L _) z with b|b
  · exact Or.inl ⟨h _ _ b,h _ _ (by omega)⟩
  exact Or.inr ⟨h _ _ b,h _ _ (by omega)⟩

end Hex.Honey.Radial