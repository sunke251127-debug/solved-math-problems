import Patterns.ExcessSupport
import Patterns.ExcessCut

/-!
# Both constants are sharp for actual binary word counts

The examples use odd central scores and weight equal to the square
of the score. They work above every retained-score cutoff and have
positive support at every step, not only in the limit.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Filter Topology

variable {e : Bool} {m : ℕ}

def exampleAt (e : Bool) (K m i : ℕ) : Center :=
  ⟨false,e,1,0,3*(i+K)+(3+(if e then 1 else 0)+m)/2,2*(i+K)+1,
    by decide,by omega,by omega⟩

theorem example_edge (e : Bool) (K m i : ℕ) : edge (exampleAt e K m i) = e := by
  cases e <;> rfl

theorem example_excess (h : HermiteRate.special e m) (K i : ℕ) :
    excess (exampleAt e K m i) = m := by
  cases e
  · change m=3 ∨ m=5 at h
    change 2*(3*(i+K)+(3+0+m)/2)-(2*(2*(i+K)+1+0)+(2*(i+K)+1+0)+0) = m
    omega
  change m=10 at h
  change 2*(3*(i+K)+(3+1+m)/2)-(2*(2*(i+K)+1+0)+(2*(i+K)+1+0)+1) = m
  omega

theorem grows (e : Bool) (K m : ℕ) :
    Tendsto (fun i => (exampleAt e K m i).k) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun i : ℕ => i) _ tendsto_id
  intro i
  change i ≤ 2*(i+K)+1
  omega

theorem sharp (h : HermiteRate.special e m) (K : ℕ) :
    ∃ (c : ℕ → Center) (z : ℕ → ℝ),
      (∀ i, (c i).fits 1 K ∧ (c i).p=1 ∧ edge (c i)=e ∧ excess (c i)=m ∧
        z i=((c i).k:ℝ)^2 ∧ 0 < (c i).row (z i) (c i).k) ∧
      Tendsto (fun i => (c i).k) atTop atTop ∧ Tendsto z atTop atTop ∧
      Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e)) := by
  let c := exampleAt e K m
  let z (i : ℕ) := ((c i).k:ℝ)^2
  have hh (i) : 0 < ((c i).k:ℝ) := by exact_mod_cast (show 0 < (c i).k from (c i).hk)
  have hz (i) : 0 < z i := sq_pos_of_pos (hh i)
  have hk := grows e K m
  have ht : Tendsto (fun i => ((c i).k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  refine ⟨c,z,?_,hk,?_,?_⟩
  · intro i
    have hm : excess (c i)=m := example_excess h K i
    refine ⟨⟨le_rfl,?_⟩,rfl,example_edge e K m i,hm,rfl,
      support rfl (hz i) ((special_ge h).trans hm.ge)⟩
    change K ≤ 2*(i+K)+1
    omega
  · exact tendsto_atTop_mono (f:=fun i => ((c i).k:ℝ)) (fun i =>
      le_self_pow₀ (show (1:ℝ) ≤ (c i).k by exact_mod_cast (c i).hk) (by decide : (2:ℕ) ≠ 0)) ht
  apply (fixed_iff (c:=c) hk (fun _ => rfl) hz (example_edge e K m) (special_ge h)
    (example_excess h K)).mpr
  refine ⟨h,?_⟩
  apply ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht).congr'
  filter_upwards with i
  change 1/((c i).k:ℝ) = ((c i).k:ℝ)/((c i).k:ℝ)^2
  have := hh i
  field_simp

end Patterns.Weighted.Excess
