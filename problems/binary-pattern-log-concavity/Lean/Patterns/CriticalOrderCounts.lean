import Patterns.CriticalOrderCorners
import Patterns.CriticalOrderBounds
import Patterns.TurningCount

/-!
# Counting corners and selecting either optimizer in a tie

The number of actual corners is the increment of the shorter
optimal length. For the length ratio the choice at a tie has
no effect. Both statements hold for every critical order.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

namespace Switches

variable {P K J : ℕ} {c : Center} {t : ℝ} (h : Switches P K c t)
  {g : ℝ → ℝ} {m : ℝ → ℕ} {d f : ℝ → Center}

theorem count (hd : h.Corners g) :
    ∀ᶠ M in atTop, ∀ z > t, (cornersIn g z (h.swapWeight M)).Finite ∧
      (cornersIn g z (h.swapWeight M)).ncard = h.bestLengthAt z - M := by
  obtain ⟨u,hu,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  have hw := h.swap_limit.mono_right nhdsWithin_le_nhds
  filter_upwards [hw.eventually_lt_const hu,eventually_ge_atTop h.N] with M hx hM z hz
  exact (h.location hz).count (fun _ ha _ hb => h.swap_anti ha hb)
    hM (fun _ he => (hm ⟨he.1,he.2.trans_lt hx⟩).2) hz

theorem count_rate (hd : h.Corners g) :
    ∀ᶠ M in atTop, Tendsto
      (fun z => ((cornersIn g z (h.swapWeight M)).ncard:ℝ)*parameter t h.e z)
      (𝓝[>] t) (𝓝 h.lengthScale) := by
  have hp := (parameter_limit t h.order_pos).mono_right nhdsWithin_le_nhds
  filter_upwards [h.count hd] with M hM
  have hh := h.best_limit.sub (hp.const_mul (M:ℝ))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [h.best_grows.eventually (eventually_ge_atTop M),self_mem_nhdsWithin]
    with z hz ht
  rw [(hM z ht).2,Nat.cast_sub hz,sub_mul]

theorem chosen_ratio (hm : ∀ᶠ z in 𝓝[>] t, h.Chosen z (m z)) :
    Tendsto (fun z => (m z:ℝ)/h.firstLengthAt z)
      (𝓝[>] t) (𝓝 (radical h.e ((h.e:ℝ)+1))) := by
  have hi := h.ratio.add (invN_tendsto.comp h.first_grows)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h.ratio hi
  · filter_upwards [hm] with z hz
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (hz.elim Eq.ge (fun he => (Nat.le_succ _).trans he.1.ge))
  filter_upwards [hm] with z hz
  change (m z:ℝ)/h.firstLengthAt z ≤ (h.bestLengthAt z:ℝ)/h.firstLengthAt z +
    1/h.firstLengthAt z
  rw [← add_div,← Nat.cast_succ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (hz.elim (fun he => he.trans_le (Nat.le_succ _)) (fun he => he.1.le))

theorem band_ratio (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (he : NoFixed P K J t)
    (hd : ∀ᶠ z in 𝓝[>] t, bandBest P K J (d z) z)
    (hf : ∀ᶠ z in 𝓝[>] t, bandFirst P K J (f z) z) :
    Tendsto (fun z => ((d z).n:ℝ)/(f z).n) (𝓝[>] t) (𝓝 (radical h.e ((h.e:ℝ)+1))) := by
  have hh := h.eventual hk hj he
  apply (h.chosen_ratio (m:=fun z => (d z).n) ((hh.and hd).mono
    fun _ hz => ((hz.1.winners _).mp hz.2).2)).congr'
  filter_upwards [hh,hf] with z r hz
  rw [((r.earliest _).mp hz).2]

theorem global_ratio (hk : 1 ≤ K) (he : escapes P K t) (hb : Turning.Bounded P K t)
    (hd : ∀ᶠ z in 𝓝[>] t, optimizer P K (d z) z)
    (hf : ∀ᶠ z in 𝓝[>] t, firstFails P K (f z) z) :
    Tendsto (fun z => ((d z).n:ℝ)/(f z).n) (𝓝[>] t) (𝓝 (radical h.e ((h.e:ℝ)+1))) := by
  have hh := h.complete hk he hb
  apply (h.chosen_ratio (m:=fun z => (d z).n) ((hh.and hd).mono
    fun _ hz => ((hz.1.winners _).mp hz.2).2)).congr'
  filter_upwards [hh,hf] with z r hz
  rw [((r.first _).mp hz).2]

end Switches

end Patterns.Weighted.CriticalOrder
