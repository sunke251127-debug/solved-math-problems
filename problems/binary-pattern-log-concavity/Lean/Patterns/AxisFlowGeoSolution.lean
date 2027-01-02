import Patterns.AxisFlowGeoCenter

/-!
# An interior geometric tilt at every admissible length

The upper endpoint uses only nonnegativity of
the mean cost. Continuity gives existence. No
uniqueness or inverse function argument is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

theorem GeoLaw.solve (h : GeoLaw F E V)
    (hw : ∀ q, 0 < q → q < 1 → VarianceLine p i q (E q) (V q))
    (hp : 55 ≤ p) (hs : 256 ≤ s)
    (hn : i*(p:ℝ)/2 + 47/200*p*s ≤ (n:ℝ)+1/2) :
    ∃ q M, Tilt s q M ∧ 47/200*(p:ℝ)*s ≤ M ∧ E q+M=(n:ℝ)+1/2 := by
  let L := 47/200*(p:ℝ)*s
  let R := (n:ℝ)+1/2
  let f (x : ℝ) := E (1-(s:ℝ)/x)+x
  have hl : L ≤ R := by
    unfold L R
    linarith only [hn,show 0 ≤ (i:ℝ)*p by positivity]
  have hc : ContinuousOn f (Icc L R) := by
    intro x hx
    have ht := center_tilt hp hs hx.1
    have hh : ContinuousAt (fun y : ℝ => 1-(s:ℝ)/y) x :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id ht.pos.ne')
    exact (((h.second ht.q_pos ht.upper).continuousAt.comp (f:=fun y : ℝ => 1-(s:ℝ)/y) hh).add
      continuousAt_id).continuousWithinAt
  have he : f L ≤ R := by
    have hx := initial_cost hw hp hs (rfl : L=47/200*(p:ℝ)*s)
    exact (add_le_add hx le_rfl).trans hn
  have hu : R ≤ f R := by
    have ht := center_tilt hp hs hl
    exact le_add_of_nonneg_left ((hw _ ht.q_pos ht.upper).nonneg (by omega) ht.q_pos ht.upper)
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hl hc (show R ∈ Icc _ _ from ⟨he,hu⟩)
  exact ⟨_,x,center_tilt hp hs hx.1,hx.1,hf⟩

theorem cost_concentration (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4)
    (hn : i*(p:ℝ)/2 + 47/200*p*s ≤ (n:ℝ)+1/2) : Tests m p n i 0 s := by
  obtain ⟨E,V,hf,hw⟩ := cost_band m hb (by omega : 0 < p) i
  obtain ⟨q,M,h,hm,he⟩ := hf.solve hw hp hs hn
  have hv := (hw q h.q_pos h.upper).bound hp hs hi h.q_pos h.upper (h.time_lower hp hm)
    (h.center_scale (by omega : 0 < p)) (hn.trans he.ge)
  have hh := hf.pos h.q_pos h.upper
  rw [moment_zero] at hh
  refine ⟨q,M,12/25,⟨h,cost_mono m p i 0,hh,le_rfl,?_⟩⟩
  rw [hf.centered h.q_pos h.upper (fun _ ht => cost_derivative ht m p i 0) he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv hh.le

end Patterns.Weighted.AxisFlow
