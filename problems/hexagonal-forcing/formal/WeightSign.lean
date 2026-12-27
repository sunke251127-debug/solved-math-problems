import CrossingFactor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! The remaining factor in a difference at any two positions
is positive on the entire positive half-line. -/
namespace Hex.Honey.Charge
variable {n i j : ℕ} {z : ℝ}

theorem pulse_positive (p : 0<z) (n : ℕ) : 0<(pulse z n).a ∧ 0<(pulse z n).b := by
  induction n with
  | zero =>
    simp only [pulse]
    constructor <;> positivity
  | succ n ih =>
    obtain ⟨x,y⟩ := ih
    simp only [pulse]
    constructor <;> positivity

theorem weight_positive (p : 0<z) (g : i<j) (n : ℕ) : 0<weightBetween n i j z := by
  apply Finset.sum_pos _ (Finset.nonempty_Ico.mpr g)
  intro t _
  have w := (pulse_positive p (n-2-2*t)).1
  unfold scaleAt wave detK
  positivity

theorem map_pulse {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (z : R) (n : ℕ) :
    f (pulse z n).a=(pulse (f z) n).a ∧ f (pulse z n).b=(pulse (f z) n).b := by
  induction n with
  | zero => simp [pulse,map_ofNat]
  | succ n ih => simp [pulse,map_ofNat,ih]

theorem map_weight {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (n i j : ℕ) :
    f (weightBetween n i j z)=weightBetween n i j (f z) := by
  simp only [weightBetween,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp [scaleAt,wave,detK,map_ofNat,map_pulse]

end Hex.Honey.Charge
