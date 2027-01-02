import Patterns.ExcessRegular
import Patterns.ExcessDivide

/-!
# Sharp limiting losses at the singular scale

When the parameter tends to zero, only the central odd-power
term needs division. Either parity of the two neighbors is
handled by the unmodified limit. The resulting expressions are
exactly the two rational bounds computed from the Hermite model.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {m : ℕ}

theorem rewrite_rate (e : Bool) (r s m : ℕ) (q y : ℝ) :
    rate e r s m q y = 4*(1+q) *
      (profile e q y (r-1) (s-1) (m+3) * profile e q y (r+1) (s+1) (m-3) /
        (profile e q y r s m / y)^2 - y^2) := by
  rw [rate,quotientAt,div_pow,div_div_eq_mul_div]
  ring

theorem neighbors (e : Bool) (d : ℕ) :
    value e 0 (HermiteRate.index e d+3) * value e 0 (HermiteRate.index e d-3) =
      HermiteRate.deficit d := by
  have he := det_value e 0 (HermiteRate.index e d)
  rw [HermiteRate.origin,HermiteRate.initial,HermiteRate.factor,zero_mul] at he
  linarith only [he]

theorem singular_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 0)) (hp : ∀ i, 0 < x i) (e : Bool) (d : ℕ) :
    Tendsto (fun i => rate e (r i) (s i) (HermiteRate.index e d) (k i:ℝ)⁻¹ (x i))
      atTop (𝓝 (HermiteRate.bound e d)) := by
  let m := HermiteRate.index e d
  have hl := profile_limit hk (hr.sub 1) (hs.sub 1) hx e (m+3)
  have hu := profile_limit hk (hr.add 1) (hs.add 1) hx e (m-3)
  have hm := middle_limit hk hr hs hx hp e d
  have hq := (tendsto_const_nhds (x:=(1:ℝ))).add (inverse_limit hk)
  have he := ((tendsto_const_nhds (x:=(4:ℝ))).mul hq).mul
    (((hl.mul hu).div (hm.pow 2) (pow_ne_zero 2 (HermiteRate.linear_pos e d).ne')).sub (hx.pow 2))
  unfold m at he
  rw [add_zero,mul_one,neighbors,zero_pow (by decide),sub_zero,← mul_div_assoc,
    HermiteRate.ratio] at he
  exact he.congr' (Eventually.of_forall fun i => (rewrite_rate _ _ _ _ _ _).symm)

theorem zero_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 0)) (hp : ∀ i, 0 < x i) (e : Bool) (hm : 3 ≤ m) :
    ∃ y ≤ HermiteRate.peak e,
      (y = HermiteRate.peak e ↔ HermiteRate.special e m) ∧
      Tendsto (fun i => rate e (r i) (s i) m (k i:ℝ)⁻¹ (x i)) atTop (𝓝 y) := by
  rcases HermiteRate.parity e hm with h|⟨d,rfl⟩
  · refine ⟨0,(HermiteRate.peak_pos e).le,iff_of_false (HermiteRate.peak_pos e).ne ?_,?_⟩
    · intro he
      obtain ⟨d,_,rfl⟩ := HermiteRate.special_iff.mp he
      rw [HermiteRate.initial] at h
      exact h.not_ge (neg_nonpos.mpr (HermiteRate.deficit_pos d).le)
    simpa [HermiteRate.loss] using regular hk hr hs hx (regular_zero h)
  refine ⟨_,HermiteRate.best e d,?_,singular_limit hk hr hs hx hp e d⟩
  rw [HermiteRate.best_iff]
  cases e <;> simp only [HermiteRate.top,HermiteRate.index,HermiteRate.special,
    Bool.false_eq_true,if_false,if_true] <;> omega

end Patterns.Weighted.Excess
