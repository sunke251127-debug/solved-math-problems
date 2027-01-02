import Patterns.SlopeExceptions

/-!
Sharp rate, parallel asymptote, and a fixed violating center
in each of the two ways that the valid set can be bounded here.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set Topology

example (z : ℝ) (hz : 0 ≤ z) : reference 1 1 z = 2/3 - 4/3*z := by
  have ha := Slope.lower (P:=1) (K:=1) le_rfl le_rfl hz
  have hb := Slope.upper (P:=1) le_rfl 1 hz
  norm_num [firstOddAtLeast,Ray.rate,Slope.width,scale] at ha hb
  exact le_antisymm hb (sub_le_iff_le_add.mpr ha)

example : IsLeast {d : ℝ | ∀ x y : ℝ, 0 ≤ x → x ≤ y →
    reference 5 4 x - reference 5 4 y ≤ d*(y-x)} (4/175) := by
  rw [show (4:ℝ)/175 = Ray.rate 5 (firstOddAtLeast 4) by norm_num [Ray.rate,firstOddAtLeast]]
  exact Slope.optimal (by decide) 4

example : Tendsto (fun z : ℝ => reference 5 4 z + (4/175)*z)
    atTop (𝓝 (50/21)) := by
  have h := Slope.corrected_limit (P:=5) (by decide) 4
  norm_num [Slope.intercept,Slope.width,scale,firstOddAtLeast,Ray.rate] at h ⊢
  exact h

example (x : ℝ) (hx : 0 ≤ x) : reference 5 4 x < 50/21 - (4/175)*x := by
  have h := Slope.parallel_strict (P:=5) (K:=4) (by decide) (by decide) hx
  norm_num [Slope.intercept,Slope.width,scale,firstOddAtLeast,Ray.rate] at h
  linarith only [h]

example : cap 6 4 = Ici 0 ∧ valid 6 4 ⊆ Icc 0 (434844533678240/1000000000000) := by
  obtain ⟨t,ht,hc⟩ := Slope.root6_4
  exact ⟨Slope.exceptional_unbounded_cap (.inr (.inl ⟨rfl,.inl rfl⟩)),
    fun _ hz => ⟨hz.1,(hc.bound hz).2.trans ht.2.le⟩⟩

example : Joint.fails 7 6 Slope.word7_6 31657 := by
  obtain ⟨t,ht,hc⟩ := Slope.root7_6
  exact hc.right _ (ht.2.trans (by norm_num))

example : ∃ c : Center, c.k ≤ 5 ∧ ∀ᶠ z : ℝ in atTop, Joint.fails 2 4 c z :=
  Slope.top_failure (P:=2) (K:=4) (by decide) (by decide) (by decide)

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ¬ BddAbove (valid P K)) :
    firstOddAtLeast K ≤ P ∧ ¬Slope.Exceptional P K :=
  Slope.necessary hp hk h

example : LocalAxis.DetectsBoth 7 4 ↔ ∃ N, LocalAxis.Table 7 4 N univ :=
  Slope.detection (by decide) (by decide) (.inr (.inr (.inr ⟨rfl,.inl rfl⟩)))
