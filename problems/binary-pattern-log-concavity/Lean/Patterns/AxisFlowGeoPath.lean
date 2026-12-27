import Patterns.AxisFlowGeoFactors

/-!
# An estimate valid for every path activity

Even paths use only pairs. An odd path retains
one ordinary step. The displacement term is added
before choosing a common test value.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density PathSpectrum

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem cluster_band (hp : 0 < p) (hz : 0 ≤ z) {r : List ℝ} (h : InRange r) :
    InBand p (2*r.length) (cluster p z r) := by
  induction r with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact ⟨_,_,GeoLaw.one,fun q _ _ => VarianceLine.zero p q⟩
  | cons b r ih =>
    have hb := mul_nonneg (h b (by simp)).1 hz
    have hh : InBand p 2 (blockMass p (b*z)) :=
      ⟨_,_,block_law hp hb,fun _ hq hu => VarianceLine.pair hp hb hq hu⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact hh.mul (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem index_band (hp : 0 < p) (hz : 0 ≤ z) (i : ℕ) :
    InBand p i (indexMass p z i) := by
  obtain ⟨r,hr,hl,he⟩ := path_split i
  have hh := cluster_band hp hz hr
  rcases (show i=2*r.length ∨ i=1+2*r.length by omega) with ht|ht
  · subst i
    apply hh.same
    intro q hq hu
    rw [indexMass,he,cluster_eval hp hq hu]
  subst i
  have ho : InBand p 1 (words p) :=
    ⟨_,_,ordinary_law hp,fun _ _ _ => VarianceLine.one _ _⟩
  apply (ho.mul hh).same
  intro q hq hu
  rw [indexMass,he,pow_add,pow_one,mul_assoc,cluster_eval hp hq hu]

end Patterns.Weighted.AxisFlow
