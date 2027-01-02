import Patterns.AxisFlowCentralUniform
import Patterns.AxisFlowInside

/-!
# Two simultaneous variance estimates on an unmarked row

The order-relative bound controls a single Pascal step.
The width-relative bound also limits the charge when
the mean is large compared with the order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

structure MomentBounds (p s : ℕ) (H V x y : ℝ) : Prop where
  floor : 205/1000*((s:ℝ)+1)*p ≤ H
  nn : 0 ≤ V
  scale : ((s:ℝ)+1)*V ≤ x*H*(H+((s:ℝ)+1))
  width : V ≤ y*((s:ℝ)+1)*(p:ℝ)^2

abbrev PureBounds (p s : ℕ) (f : ℕ → ℝ) :=
  MomentBounds p s (freeMean f s) (spread f s) (548/1000) (113/1000)

abbrev FullBounds (p s : ℕ) (f : ℕ → ℝ) :=
  MomentBounds p s (freeMean f s) (spread f s) (57/100) (114/1000)

theorem Middle.pure (h : Middle p n i s) (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+4) : PureBounds p s (tier m p n i 0) := by
  have hs' : 256 ≤ s := by omega
  obtain ⟨E,V,hf,hw⟩ := cost_band m hb (by omega : 0 < p) i
  obtain ⟨q,M,ht,hm,he⟩ := hf.solve hw hp hs' h.real
  have hv := (hw q ht.q_pos ht.upper).bound hp hs' hi ht.q_pos ht.upper (ht.time_lower hp hm)
    (ht.center_scale (by omega : 0 < p)) (h.real.trans he.ge)
  have hh := hf.pos ht.q_pos ht.upper
  rw [moment_zero] at hh
  have ha := hf.centered ht.q_pos ht.upper (fun _ ht => cost_derivative ht m p i 0) he
  have hc : Concentrated (costSum m p i 0) n s q M (12/25) := by
    refine ⟨ht,cost_mono m p i 0,hh,le_rfl,?_⟩
    rw [ha,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv hh.le
  have hu := hc.absolute (p:=p) (by
    rcases le_total M (19/40*((p:ℝ)*s)) with hl|hl
    · exact Or.inl hl
    right
    rw [ha,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hw q ht.q_pos ht.upper).budget hp hs' hi ht hl) hh.le)
  rw [← cost_row]
  exact ⟨hc.minimum hp hs hm,hc.spread_nn,hc.order_bound hp hs hm,
    by linarith only [hu,sq_nonneg (p:ℝ)]⟩

theorem Inside.pure (h : Inside p n i a s) (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+4) : PureBounds p s (tier m p n i a) := by
  rw [shifted_tier m p i h.le]
  exact h.middle.pure m hb hp hs hi

end Patterns.Weighted.AxisFlow
