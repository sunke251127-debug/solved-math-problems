import Patterns.AxisFlowArcTile

/-!
# The length polynomial and an ordinary-step mark

Start the recurrence one place earlier. A boundary
contribution is then defined at every index, even
at zero. The second recurrence marks the position
of an ordinary step and omits its weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveF (S Z : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | j+2 => S*waveF S Z (j+1)+Z*waveF S Z j

def waveU (S Z : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | j+2 => waveF S Z (j+1)+S*waveU S Z (j+1)+Z*waveU S Z j

def waveValue (S Z B : ℂ) (r : ℕ) := waveF S Z (r+1)+B*waveF S Z r

def waveMark (S Z B : ℂ) (r : ℕ) := waveU S Z (r+1)+B*waveU S Z r

theorem waveF_step (S Z : ℂ) (j : ℕ) :
    waveF S Z (j+2) = S*waveF S Z (j+1)+Z*waveF S Z j := rfl

theorem waveU_step (S Z : ℂ) (j : ℕ) :
    waveU S Z (j+2) = waveF S Z (j+1)+S*waveU S Z (j+1)+Z*waveU S Z j := rfl

theorem wave_tile (p : ℕ) (z : ℝ) (X : ℂ) (r : ℕ) :
    arcTile p z X r = waveF (arcStep p X) (z*X^p) (r+1) := by
  induction r using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [arcTile,waveF]
  | more j ih ih' =>
    rw [arcTile,ih,ih'] <;> rfl

theorem wave_mark (p : ℕ) (z t : ℝ) (X : ℂ) (r : ℕ) (hm : 2*M = 1+(t:ℂ)*p)
    (hj : J = (t:ℂ)*arcCost p X-M*arcStep p X) :
    arcMark p z t z X r = r*M*waveF (arcStep p X) (z*X^p) (r+1)+
      J*waveU (arcStep p X) (z*X^p) (r+1) := by
  have he : (z:ℂ)+(z:ℂ)*t*p = 2*M*z := by rw [hm]; ring
  induction r using Nat.twoStepInduction with
  | zero => simp [arcMark,waveU]
  | one =>
    simp only [arcMark,waveF,waveU,Nat.cast_one,hj]
    ring
  | more j ih ih' =>
    rw [arcMark,he,ih,ih',wave_tile,wave_tile,
      waveU_step _ _ (j+1),waveF_step _ _ (j+1),hj]
    push_cast
    ring

end Patterns.Weighted.AxisFlow
