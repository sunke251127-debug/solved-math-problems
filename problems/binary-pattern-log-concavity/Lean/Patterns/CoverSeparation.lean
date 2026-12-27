import Patterns.CoverContinuous
import Patterns.TurningSeparation

/-!
# Which centers can have long minimizing words?

Compare with the band minimum at the limit point. A long
minimizer requires equality with the reference there. Equality
then forces the orientation, pattern length and score. There
is no strict-failure assumption, so this also treats ties.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift Turning CriticalOrder Filter Topology Set

variable {P K J M N : ℕ} {z t : ℝ} {c : Center}

def Allows (P K J N : ℕ) (b : Prop) (z : ℝ) :=
  ∀ c : Center, bandBest P K J c z → c.n ≤ N ∨ b ∧ Target P K c

theorem Allows.mono {b : Prop} (h : Allows P K J N b z) (hi : N ≤ M) :
    Allows P K J M b z := by
  intro c hc
  exact (h c hc).imp_left (fun hh => hh.trans hi)

theorem weak_target (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 1 ≤ t) (hc : c.fits P K) : ∀ᶠ x in around t,
    trial c x.1 x.2 ≤ minimum P K J x.1 → t ∈ LongPattern.window P K J ∧ Target P K c := by
  have ht' := zero_lt_one.trans_le ht
  have hr := le_reference hp hk hj ht'.le
  have hl := reference_le hp hk ht'.le c hc
  rcases (hr.trans hl).eq_or_lt with he|he
  · have hd := le_antisymm hr (hl.trans he.ge)
    have hv : t ∈ LongPattern.window P K J :=
      ⟨ht'.le,hd ▸ glb hp hk hj ht'.le⟩
    have h := (quotient_limit c ht'.le).symm.trans (he.symm.trans hd)
    obtain ⟨hb,hs,hw,hi⟩ := active (c.atWeight t ht'.le) hp hk hc.1 hc.2 ht h
    exact Eventually.of_forall fun _ _ => ⟨hv,hb,hs,hw,hi⟩
  have h₁ := (quotient c).joint (quotient_origin c ht'.le)
  have h₂ : Tendsto (fun x : ℝ × ℕ => minimum P K J x.1) (around t)
      (𝓝 (minimum P K J t)) := (positive hp hk hj ht').tendsto.comp tendsto_fst
  filter_upwards [supported c ht',h₂.eventually_lt h₁ he] with x hx hh
  exact fun h => (h.not_gt (hh.trans_eq hx.2)).elim

theorem near (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 1 ≤ t) : ∃ N, ∀ᶠ z in 𝓝 t,
    Allows P K J N (t ∈ LongPattern.window P K J) z := by
  let B := Uniform.bound P K J
  have hh : ∀ᶠ x in around t, ∀ c ∈ columns P K J B,
      trial c x.1 x.2 ≤ minimum P K J x.1 → t ∈ LongPattern.window P K J ∧ Target P K c :=
    (eventually_all_finite (column_count P K J B).1).mpr fun _ hc =>
      weak_target hp hk hj ht hc.1
  obtain ⟨N,hN⟩ := Joint.rectangle (p:=fun z n => ∀ c ∈ columns P K J B,
    trial c z n ≤ minimum P K J z → t ∈ LongPattern.window P K J ∧ Target P K c) hh
  refine ⟨N,?_⟩
  filter_upwards [hN,lt_mem_nhds (zero_lt_one.trans_le ht)] with z he hz c hc
  rcases le_or_gt c.n N with hn|hn
  · exact .inl hn
  have hz' : 0 ≤ z := le_of_lt hz
  obtain ⟨hi,hf,hb,hl⟩ := hc
  have hg := hl.isGLB.unique (glb hp hk hj hz')
  have hw := Uniform.below hp hk hz' hf hi hb (hg.le.trans (le_reference hp hk hj hz'))
  obtain ⟨hv,hd⟩ := he c.n hn.le (resize c 1 le_rfl) ⟨hf,hi,hw,rfl⟩ hg.le
  exact .inr ⟨hv,hd.base,hd.start,hd.length,hd.score⟩

end Patterns.Weighted.Cover
