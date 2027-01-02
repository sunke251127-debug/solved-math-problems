import Patterns.AxisFlowEllipseCube

/-!
# A rational envelope from ten standard deviations onward

For width times absolute angle at most two,
pay for 46 powers of the standardized angle.
This also controls polynomial factors from the
differences and the two markings.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

def ellipseBase (u : ℝ) := 1+(5/6*u)^2/278

theorem ellipse_sixth (hu : 10 ≤ |u|) :
    (u/10)^2*ellipseBase 10^6 ≤ ellipseBase u^6 := by
  have ha : 0 < ellipseBase 10 := by unfold ellipseBase; positivity
  have hb : 0 < ellipseBase u := by unfold ellipseBase; positivity
  have hh := one_add_mul_le_pow
    (show -2 ≤ ellipseBase u/ellipseBase 10-1 by linarith only [div_pos hb ha]) 6
  rw [show 1+(ellipseBase u/ellipseBase 10-1)=ellipseBase u/ellipseBase 10 by ring,
    div_pow] at hh
  rw [← le_div_iff₀ (pow_pos ha 6)]
  apply le_trans _ hh
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hu 2
  rw [sq_abs] at hv
  norm_num [ellipseBase] <;> linarith only [hv]

theorem ellipse_46 (hu : 10 ≤ |u|) (hv : 0 ≤ v)
    (hh : v*ellipseBase u^138 ≤ 1) :
    v*(u/10)^46 ≤ 5/10^14 := by
  have ht := pow_le_pow_left₀ (by unfold ellipseBase; positivity) (ellipse_sixth hu) 23
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at ht
  have he : 10^14/5 ≤ ellipseBase 10^138 := by norm_num [ellipseBase]
  have hl : (u/10)^46*(10^14/5) ≤ ellipseBase u^138 := by
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (u/10)^46)).trans ht
  have hm := (mul_le_mul_of_nonneg_left hl hv).trans hh
  rw [← mul_assoc] at hm
  exact ((le_div_iff₀ (by norm_num : 0 < (10:ℝ)^14/5)).mpr hm).trans_eq (by norm_num)

theorem SaddlePoint.root_tail (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (hl : (c.p:ℝ)*|t| ≤ 2) (ht : 10 ≤ |waveSD c z x*t|)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14 ∧
    ‖B‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14 := by
  have hu : 5/6 ≤ 1-((c.p:ℝ)*|t|)^2/24 := by
    linarith only [pow_le_pow_left₀ (by positivity) hl 2]
  obtain ⟨ha,hb⟩ := h.cubic_power hk (by norm_num : (0:ℝ) ≤ 5/6) hu hh
  exact ⟨ellipse_46 ht (pow_nonneg (norm_nonneg A) _) ha,
    ellipse_46 ht (pow_nonneg (norm_nonneg B) _) hb⟩

end Patterns.Weighted.AxisFlow
