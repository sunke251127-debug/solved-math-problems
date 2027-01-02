import Patterns.AxisPressureProfile
import Patterns.AxisClosed

/-!
# The unmarked row is a literal word count

We use just direction III and a single split, namely the
extra pattern with first run p+1 and final run one. The
center score is always positive. Its left neighbor may be zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis

variable {p n k K : ℕ} {z D : ℝ}

def model (hp : 1 ≤ p) (hz : 0 ≤ z) : Family z :=
  ⟨false,false,p,0,hp,z,hz,le_rfl⟩

def center (hp : 1 ≤ p) (hn : 1 ≤ n) (hk : 1 ≤ k) : Center :=
  ⟨false,false,p,0,n,k,hp,hn,hk⟩

theorem literal (hp : 1 ≤ p) (hz : 0 ≤ z) (hn : 1 ≤ n) (hk : 1 ≤ k) (i : ℕ) :
    mainRow (model hp hz).model p n i = (center hp hn hk).row z i := by
  let w := model hp hz
  change mainRow w.model p n i = w.words n i
  rw [w.words_eq_entry n i hn]
  rfl

theorem support (hp : 2 ≤ p) (hz : 0 ≤ z) (hn : 1 ≤ n) (i : ℕ) :
    0 < mainRow (model (by omega : 1 ≤ p) hz).model p n i ↔ 2*i ≤ n := by
  have hp' : 1 ≤ p := by omega
  rw [literal hp' hz hn (k:=1) le_rfl]
  exact (center hp' hn (k:=1) le_rfl).support_fixed hz hp i

theorem solid (hp : 2 ≤ p) (hz : 0 ≤ z) (hn : 1 ≤ n) :
    Solid (mainRow (model (by omega : 1 ≤ p) hz).model p n) := by
  intro i j hij hj
  have ht := (support hp hz hn j).mp hj
  exact (support hp hz hn i).mpr (by omega)

theorem accepts (hp : 1 ≤ p) (hz : 0 ≤ z) (hn : 1 ≤ n)
    (h : ∀ k, ∀ hk : 1 ≤ k, K ≤ k → 0 < (center hp hn hk).row z k →
      D ≤ (center hp hn hk).gap z) :
    Accepts K D (mainRow (model hp hz).model p n) := by
  intro i hi hs
  have hk : 1 ≤ i+1 := by omega
  rw [literal hp hz hn hk] at hs
  have he := h (i+1) hk hi hs
  rw [literal hp hz hn hk,literal hp hz hn hk,literal hp hz hn hk]
  change D ≤ (((i+1:ℕ):ℝ)+1) * (1 -
    (center hp hn hk).row z i * (center hp hn hk).row z (i+2) /
      (center hp hn hk).row z (i+1)^2) at he
  rwa [Nat.cast_succ,show (i:ℝ)+1+1=i+2 by ring] at he

end Patterns.Weighted.AxisPressure
