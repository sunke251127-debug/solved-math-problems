import Patterns.SecondWords
import Patterns.SecondMonotone

/-!
# From the integer registers to the logarithmic coefficient

For descending extras with the base 10, the boundary and offset
are zero and the degree at score k is k+1. This identifies the
registers with the moments of the actual word model.
-/

noncomputable section
namespace Patterns.Weighted.Second.Bounds
open Eventual

variable {Z : ℝ} (m : Model Z) (d : ℝ)

def registers (k : ℕ) : Moments ℝ :=
  ⟨(6*d)^k*mass m k,(6*d)^k*cost m k,(6*d)^k*costSq m k⟩

theorem update (k : ℕ) :
    advance m.p d (m.z*d) (registers m d k) (registers m d (k+1)) =
      registers m d (k+2) := by
  simp only [advance,initial,registers,mass.eq_3,cost.eq_3,costSq.eq_3,
    singles,squares,pow_succ]
  congr 1 <;> ring

theorem registers_eq (hb : m.boundary = 0) (k : ℕ) :
    run m.p d (m.z*d) k = (registers m d k,registers m d (k+1)) := by
  induction k with
  | zero =>
    simp [run,initial,registers,mass,cost,costSq,squares,hb]
    ring_nf
    simp
  | succ k ih => rw [run,ih]; exact Prod.ext rfl (update m d k)

theorem positive_mass (hd : 0 < d) (k : ℕ) : 0 < (registers m d k).m :=
  mul_pos (by positivity) (mass_pos m k)

variable (w : Family Z)

theorem log_down (hb : w.base = true) (hs : w.start = true) (k : ℕ) :
    logCoeff w k = logTerm (k+1) 0 (meanCost w.model k) (variance w.model k) := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hs]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hs]
  have ho : w.offset = 0 := by simp [Family.offset,hb,hs]
  simp [logCoeff,hr,hd,ho]

theorem register_log (hb : w.base = true) (hs : w.start = true) (k : ℕ) :
    let x := registers w.model d k
    plus k x - minus k x = 24*x.m^2*logCoeff w k := by
  dsimp only
  rw [log_down w hb hs k]
  have hm := mass_pos w.model k
  simp only [registers,plus,minus,logTerm,variance,meanCost]
  push_cast
  field_simp
  ring

end Patterns.Weighted.Second.Bounds
