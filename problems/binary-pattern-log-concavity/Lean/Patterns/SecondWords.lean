import Patterns.SecondRows
import Patterns.EventualRate

/-!
# From the moments to normalized word counts

For a normalized count 1−a/n+b/n² the quadratic coefficient of
its logarithm is b−a²/2. Defining that coefficient algebraically
lets the neighboring products cancel without any logarithms of
counts outside the positive support.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Eventual Filter

variable {Z : ℝ} (w : Family Z)

def variance (m : Model Z) (r : ℕ) := costSq m r / mass m r - meanCost m r ^ 2

def logTerm (s : ℕ) (a y v : ℝ) :=
  ((s:ℝ)*((s:ℝ)-1)*v - s*(a+y+((s:ℝ)-1)/2)^2 - s*((s:ℝ)^2-1)/12)/2

def logCoeff (k : ℕ) : ℝ :=
  let r := k+w.model.rowShift
  logTerm (k+w.model.degreeShift) w.offset (meanCost w.model r) (variance w.model r)

theorem normalize (s : ℕ) {m : ℝ} (hm : 0 < m) (a c e : ℝ) :
    first s a m c/m = offsetSum s a + s*(c/m) ∧
    second s a m c e/m = logTerm s a (c/m) (e/m-(c/m)^2) +
      (offsetSum s a + s*(c/m))^2/2 := by
  unfold first second pairs logTerm offsetSum
  constructor <;> field_simp
  ring

theorem words (k : ℕ) :
    Expands (fun n => scaled w n k) 1 (wordDeficit w k)
      (logCoeff w k + wordDeficit w k ^ 2 / 2) := by
  let s := k+w.model.degreeShift
  let r := k+w.model.rowShift
  have hp : w.model.p = ((w.a+w.b : ℕ) : ℝ) := by simp [Family.model]
  have hm := mass_pos w.model r
  have hh := row_expansion w.model (w.a+w.b) hp s r w.offset
  unfold CountExpansion at hh
  have e := hh.div_const (mass w.model r)
  have he := normalize s hm w.offset (cost w.model r) (costSq w.model r)
  rw [div_self hm.ne',he.1,he.2] at e
  apply e.congr
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scaled,w.words_eq_entry n k hn]
  rfl

/-- The centered second difference of the three log coefficients. -/
def correction (k : ℕ) : ℝ :=
  2*logCoeff w k - logCoeff w (k-1) - logCoeff w (k+1)

def ratio (k n : ℕ) :=
  scaled w n (k-1)*scaled w n (k+1)/(scaled w n k*scaled w n k)

theorem neighbors (k : ℕ) :
    Expands (ratio w k) 1 (bend w k) (bend w k ^ 2/2 - correction w k) := by
  have hl := (words w (k-1)).mul (words w (k+1))
  have hc := (words w k).mul (words w k)
  simp only [one_mul,mul_one] at hl hc
  unfold ratio bend correction
  convert hl.div hc using 1
  ring

end Patterns.Weighted.Second
