import Patterns.AxisFlowRootPower
import Patterns.AxisFlowMeanLarge

/-!
# A monomer bound throughout a finite range of activities

Parametrize the activity by the two characteristic
roots. When the odd limit is low enough, the first
odd index cannot be more than eighty times the
difference between the roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem trial_param (hx : 700 ≤ x) (hu : x ≤ 10^28) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ 10^14 ∧ a*(a+1)=x := by
  have hh : Continuous (fun b : ℝ => b*(b+1)) := by fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 10^14)
    hh.continuousOn (show x ∈ Icc _ _ from
      ⟨by change 1*(1+1) ≤ x; linarith,by change x ≤ (10:ℝ)^14*(10^14+1); linarith⟩)
  exact ⟨a,ha.1,ha.2,he⟩

theorem trial_coord (hp : 1 ≤ p) (ha : 1 ≤ a) (he : a*(a+1)=z/(p:ℝ)^2) :
    coord p z = (1/(2*a+1))^2 := by
  have hp' : 0 < p := hp
  have ha' : 0 < a := by linarith
  rw [eq_div_iff (by positivity)] at he
  rw [coord,← he,one_div,inv_pow,← one_div,div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem finite_mean {Z : ℝ} (m : Model Z) (hp : m.p = (p:ℝ))
    (hw : 55 ≤ m.p) (hb : m.boundary = 0) (hj : 278 ≤ j) (ho : j%2=1)
    (hx : 700 ≤ m.z/m.p^2) (hu : m.z/m.p^2 ≤ 10^28)
    (ht : 1/50 < ((j:ℝ)+1)*scaleLoss m j) : monomers m j ≤ 3/2*m.p := by
  have hp' : 1 ≤ p := by
    rw [hp] at hw
    exact_mod_cast (show (1:ℝ) ≤ p by linarith)
  obtain ⟨a,ha,ha',he⟩ := trial_param hx hu
  have hy : (j:ℝ)+1 < 80*(2*a+1) := by
    by_contra! h
    have hh := distant_loss ha ha' hj ho h
    rw [he] at hh
    exact ht.not_ge hh
  have hd : 0 < 2*a+1 := by linarith
  have hh : ((j:ℝ)+1)*(1/(2*a+1)) < 80 := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hd]
    exact hy
  rw [hp] at he
  have hc := coord_mem hp' m.hz
  have hf := fixed_upper hc (by positivity : 0 ≤ 1/(2*a+1)) (trial_coord hp' ha he) j
  linarith only [mean_coord m hp hb ho,hf,hh,hc.1,hw]

end Patterns.Weighted.AxisFlow
