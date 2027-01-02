import Patterns.JointGap

/-!
# Uniform length thresholds near an activity

The product filter expresses simultaneous variation in weight and
length. Extracting a rectangle produces one length bound for an
entire neighborhood of the chosen positive weight.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Set

abbrev around (z : ℝ) := 𝓝 z ×ˢ (atTop : Filter ℕ)

variable {z : ℝ}

theorem rectangle {p : ℝ → ℕ → Prop}
    (h : ∀ᶠ x in around z, p x.1 x.2) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝 z, ∀ n ≥ N, p t n := by
  obtain ⟨a,ha,b,hb,hc⟩ := eventually_prod_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  exact ⟨N,ha.mono (fun _ ht n hn => hc ht (hN n hn))⟩

theorem tendsto_pair (z : ℝ) :
    Tendsto (fun x : ℝ × ℕ => (x.1,1/(x.2:ℝ))) (around z) (𝓝 (z,0)) :=
  tendsto_fst.prodMk_nhds (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_snd)

theorem Fraction.joint (f : Fraction) (h : atPair z 0 f.bot ≠ 0) :
    Tendsto (fun x : ℝ × ℕ => f.val x.1 (1/x.2)) (around z) (𝓝 (f.val z 0)) :=
  by
    have ht := (f.continuousAt h).tendsto.comp (tendsto_pair z)
    simp only [Function.comp_def] at ht
    exact ht

theorem Fraction.regular (f : Fraction) (h : atPair z 0 f.bot ≠ 0) :
    ∀ᶠ x in around z, atPair x.1 (1/x.2) f.bot ≠ 0 :=
  (((continuous_pair f.bot).tendsto (z,0)).comp (tendsto_pair z)).eventually_ne h

variable (c : Center)

theorem supported (hz : 0 < z) :
    ∀ᶠ x in around z, 0 < counts c x.1 x.2 c.k ∧
      (quotient c).val x.1 (1/x.2) = trial c x.1 x.2 := by
  have ht := ((continuous_pair (countForm c c.k)).tendsto (z,0)).comp (tendsto_pair z)
  filter_upwards [tendsto_fst.eventually (lt_mem_nhds hz),
    tendsto_snd.eventually (eventually_ge_atTop (lengthBound c)),
    ht.eventually_const_lt (count_pos c hz.le c.k)] with x hi hn hc
  have hp := count_support c (le_of_lt hi) hn hc
  exact ⟨hp,quotient_eval c (le_of_lt hi) _ hn hp⟩

theorem joint_limit (hz : 0 < z) :
    let w := c.atWeight z hz.le
    Tendsto (fun x : ℝ × ℕ => trial c x.1 x.2) (around z)
      (𝓝 (column w.model (w.correction false) c.k)) := by
  dsimp only
  rw [← quotient_limit c hz.le]
  exact ((quotient c).joint (quotient_origin c hz.le)).congr'
    ((supported c hz).mono fun _ h => h.2)

theorem uniform_comparison (hz : 0 < z) {f : ℝ → ℝ} (hf : ContinuousAt f z)
    (hl : f z < (quotient c).val z 0) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝 z, ∀ n ≥ N,
      0 < counts c t n c.k ∧ f t < trial c t n := by
  have h := (quotient c).joint (quotient_origin c hz.le)
  have h' : Tendsto (fun x : ℝ × ℕ => f x.1) (around z) (𝓝 (f z)) :=
    hf.tendsto.comp tendsto_fst
  apply rectangle
  filter_upwards [supported c hz,h'.eventually_lt h hl] with x hx ht
  exact ⟨hx.1,ht.trans_eq hx.2⟩

end Patterns.Weighted.Joint
