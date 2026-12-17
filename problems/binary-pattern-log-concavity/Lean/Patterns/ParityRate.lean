import Patterns.ParityAsymptotic
import Patterns.ParityRigidity

/-! All four cutoff constants rise to two. The first-order coefficient
and the optimal length ratio use the same root. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

def firstOrder (u v : Bool) : ℝ :=
  1+2*((u.toNat:ℝ)+v.toNat)+(if u && v then 0 else root^2-4)/2

private def scaled (s e z : ℝ) :=
  (1+2*s+(2+s)*e+(1+(2-s)*e)*(1-e)*z/2) / ((1+e)*(1+2*e))

private theorem scaled_eq {D s b : ℝ} (hd : 0 < D) :
    D*(2-(D+2-s)/2*(1-((D-1)*D/((D+1)*(D+2)))*(1+b))) =
      scaled s (1/D) (D^2*b) := by
  unfold scaled
  field_simp
  ring

private theorem scaled_limit (s : ℝ) {e z : ℕ → ℝ} {a : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun i => scaled s (e i) (z i)) atTop (𝓝 (1+2*s+a/2)) := by
  have ha := ((he.const_mul (2+s)).const_add (1+2*s)).add
    (((((he.const_mul (2-s)).const_add 1).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub he)).mul hz).div_const 2)
  have hh := ha.div ((he.const_add 1).mul ((he.const_mul 2).const_add 1)) (by norm_num)
  simp only [mul_zero,add_zero,sub_zero,mul_one,one_mul,div_one] at hh
  exact hh

private theorem size_top (u v : Bool) : Tendsto (fun K => size u v (K-1)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with K h
  unfold size
  omega

theorem bound_scaled (u v : Bool) :
    Tendsto (fun K => (size u v K:ℝ)*(2-bound u v K)) atTop (𝓝 (firstOrder u v)) := by
  let s := (u.toNat:ℝ)+v.toNat
  let d K := size u v (K-1)
  let D K := (d K:ℝ)+2
  let b K := if u && v then 0 else penalty (d K)
  have ht : Tendsto D atTop atTop := degree_top.comp (size_top u v)
  have hz : Tendsto (fun K => D K^2*b K) atTop
      (𝓝 (if u && v then 0 else root^2-4)) := by
    unfold b
    cases h : (u && v)
    · exact penalty_scaled.comp (size_top u v)
    · simp
  apply (scaled_limit s ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht) hz).congr'
  filter_upwards [eventually_ge_atTop 1] with K hK
  have he : (size u v K:ℝ)=D K := by
    unfold D d
    exact_mod_cast (show size u v K=size u v (K-1)+2 by unfold size; omega)
  have he' : D K=2*(K:ℝ)+s := by rw [← he]; unfold size s; push_cast; ring
  have ha : ((K-1:ℕ):ℝ)+2=(D K+2-s)/2 := by rw [he',Nat.cast_sub hK]; push_cast; ring
  have hb : baseRatio (d K)=(D K-1)*D K/((D K+1)*(D K+2)) := by
    unfold D baseRatio
    rw [show (d K:ℝ)+2-1=d K+1 by ring,show (d K:ℝ)+2+1=d K+3 by ring,
        show (d K:ℝ)+2+2=d K+4 by ring]
  rw [← scaled_eq (show 0 < D K by unfold D; positivity),he,bound,sharp,worst,ha]
  rw [← hb]

theorem bound_limit (u v : Bool) : Tendsto (bound u v) atTop (𝓝 2) := by
  have ht : Tendsto (fun K => (size u v K:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun K => show K ≤ size u v K by
      unfold size; omega) tendsto_id)
  have he := (tendsto_const_nhds (x := (2:ℝ))).sub ((bound_scaled u v).div_atTop ht)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hp : 0 < (size u v K:ℝ) := by exact_mod_cast (show 0 < size u v K by unfold size; omega)
  rw [mul_div_cancel_left₀ _ hp.ne',sub_sub_cancel]

theorem short_scaled {u v : Bool} (h : (u && v)=false) :
    Tendsto (fun K => (size u v K:ℝ)*fraction (target u v K)) atTop (𝓝 (root/2)) := by
  apply (short_ratio_limit.comp (size_top u v)).congr'
  filter_upwards [eventually_ge_atTop 1] with K hK
  have he : (size u v K:ℝ)=(size u v (K-1):ℝ)+2 := by
    exact_mod_cast (show size u v K=size u v (K-1)+2 by unfold size; omega)
  simp only [Function.comp_apply,target,h,Bool.false_eq_true,ite_false,he]

end Patterns.Parity
