import Patterns.EventualRate

/-! Closed expression for the first correction in the descending orientation.
No activity restriction is used. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Eventual
variable {Z : ℝ} (m : Model Z)

def disc : ℝ := m.p^2+4*m.z
def y : ℝ := m.p^2/disc m
def x (j : ℕ) : ℝ := (2*m.p*mass m (j+1)/mass m j-m.p^2)/disc m

private theorem slope_cost (hb : m.boundary = 0) (j : ℕ) :
    2*disc m * cost m j =
      ((j:ℝ)*m.p*disc m - (j+2)*m.p^2) * mass m j +
      2*(j+1)*m.p * mass m (j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [cost,mass,hb,disc]; ring
    | i+2 =>
      have e₀ := ih i (by omega)
      have e₁ := ih (i+1) (by omega)
      have h₁ : mass m (i+2) = m.p*mass m (i+1) + m.z*mass m i := by rw [mass]
      have h₂ : mass m (i+2+1) = m.p*mass m (i+2) + m.z*mass m (i+1) := by rw [mass]
      rw [cost,h₂,h₁]
      rw [show i+1+1 = i+2 by omega,h₁] at e₁
      simp only [disc,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at e₀ e₁ ⊢
      linear_combination m.z * e₀ + m.p * e₁

theorem disc_pos : 0 < disc m := by
  have hp := m.hp
  have hz := m.hz
  have h : 0 < m.p := by linarith
  unfold disc
  positivity

theorem mean_formula (hb : m.boundary = 0) (j : ℕ) :
    meanCost m j = ((j:ℝ)*m.p - y m + (j+1)*x m j)/2 := by
  have hd := disc_pos m
  have hp := mass_pos m j
  unfold meanCost y x
  field_simp
  linear_combination slope_cost m hb j

variable (w : Family Z)

theorem bend_formula (hb : w.base = true) (hs : w.start = true) (i : ℕ) :
    bend w (i+1) = w.model.p + 1 +
      (((i:ℝ)+3)^2*x w.model (i+2) + ((i:ℝ)+1)^2*x w.model i -
        2*((i:ℝ)+2)^2*x w.model (i+1))/2 := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hs]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hs]
  have he : w.model.boundary = 0 := by simp [Family.model,hb,hs]
  simp only [bend,wordDeficit,hd,hr,Nat.add_one_sub_one,Nat.add_zero,
    mean_formula w.model he,offsetSum,Nat.cast_add,Nat.cast_one]
  ring

end Patterns.Weighted.Eventual
