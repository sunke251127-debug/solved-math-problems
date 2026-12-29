import Patterns.AxisFlowFarRadical

/-!
# The signed comparison level at the first odd index

The first odd index is fixed by the starting
cutoff. Use its normalized loss to retain the
negative part of the reference in the comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farLoad (P K : ℕ) (z : ℝ) :=
  (firstOddAtLeast K:ℝ)*loss (firstOddAtLeast K) (z/(P:ℝ)^2)

def farRate (P K : ℕ) (z : ℝ) := ((firstOddAtLeast K:ℝ)+1)/Real.sqrt (z/(P:ℝ)^2)

def farLevel (P K : ℕ) (z : ℝ) := 1001/1000-farLoad P K z

theorem FarCandidate.load_data (h : FarCandidate P K c z x b) :
    431/500 < farLoad P K z ∧ farLoad P K z ≤ 3 ∧
      farRate P K z*farLoad P K z ≤ 53/25*(P:ℝ) := by
  have hp : 1 ≤ P := le_trans (by decide : 1 ≤ 18) h.region.1
  have hu := h.fits.1.trans h.data.small
  have hk := h.cutoff
  have hz := h.data.weight.le
  have ha := h.first.le
  have hx := h.region.2.2.1
  have hr : reference P K z < 137/1000 :=
    h.obstacle.1.1.2.2.1.2.2.ge.trans_lt h.obstacle.1.2.2.1
  have hm : (P:ℝ) ≤ 54 := by exact_mod_cast hu
  have hn : 0 < z/(P:ℝ)^2 := by linarith only [hx]
  have hj := hk.trans (le_firstOddAtLeast K)
  have ho := firstOddAtLeast_odd K
  have hy := coord_mem hp hz
  obtain ⟨he,hf⟩ := remote_coordinate hp hz hx
  have hh := remote_product_cap hp hz ho ha
  have hl := (remote_upper hy he hu hj ha).1
  dsimp only at hh
  have hb := hh.trans (by linarith only [hm,hl] :
    (P:ℝ)+1+upper (firstOddAtLeast K) (coord P z) ≤ 55001/1000)
  have ht := remote_twenty hy he hn hf hu hj ho ha (hb.trans (by norm_num))
  have hd := remote_active hk hn.le hr
  obtain ⟨_,hq⟩ := remote_size_bounds he ht hd hb
  refine ⟨hd,hq,?_⟩
  have hv := remote_exponent hy he hn hf hu hj ha
  have hp' : (18:ℝ) ≤ P := by exact_mod_cast h.region.1
  have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ (firstOddAtLeast K:ℝ)*
    lower (firstOddAtLeast K) (coord P z) by linarith only [ht])
  have h₂ : 0 ≤ (firstOddAtLeast K:ℝ)*loss (firstOddAtLeast K) (z/(P:ℝ)^2) :=
    by linarith only [hd]
  unfold farRate farLoad
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂,mul_le_mul_of_nonneg_right hv h₂,hh,hl,hp']

end Patterns.Weighted.AxisFlow
