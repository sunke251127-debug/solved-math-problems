import Patterns.FixedRateClassification

/-!
# Three score-only bounds after taking the weight limit

An individual center has a well-defined nonnegative rate at
every p≥2. Normalization uses k+2. All three inequalities are
strict, even in the two short exceptional remainders.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Filter Topology

variable {c : Center} {P : ℕ} {u : ℝ}

def rate (c : Center) :=
  if hp : 2 ≤ c.p then Classical.choose (exists_rate hp) else (0:ℝ)

def normalized (c : Center) := ((c.k:ℝ)+2)*rate c

theorem limit (hp : 2 ≤ c.p) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 (rate c)) := by
  rw [rate,dif_pos hp]
  exact (Classical.choose_spec (exists_rate hp)).1

theorem nonneg (hp : 2 ≤ c.p) : 0 ≤ normalized c := by
  rw [normalized,rate,dif_pos hp]
  exact mul_nonneg (by positivity) (Classical.choose_spec (exists_rate hp)).2

theorem of_limit (hp : 2 ≤ c.p) (h : HasRate c u) :
    normalized c = ((c.k:ℝ)+2)*u := by
  rw [normalized,tendsto_nhds_unique (limit hp) h]

theorem short_bound (hp : 2 ≤ c.p) (hn : c.n < Ratio.needed c) :
    normalized c < 1/2 := by
  obtain ⟨u,h,_,he,_⟩ := short hp hn
  rwa [of_limit hp h]

theorem full_shape (hp : 2 ≤ c.p) (hn : Ratio.needed c ≤ c.n) :
    ∃ r, 1 < r ∧ normalized c < shape c.p r := by
  rw [of_limit hp (full_limit hn)]
  exact (full c).2

theorem full_bound (hp : 2 ≤ c.p) (hn : Ratio.needed c ≤ c.n) :
    normalized c < 4/((c.p:ℝ)-1)^2 := by
  obtain ⟨r,hr,he⟩ := full_shape hp hn
  exact he.trans (shape_lt hr hp)

theorem ceiling (hp : 2 ≤ P) (hc : P ≤ c.p) :
    normalized c < max (1/2) (4/((P:ℝ)-1)^2) := by
  rcases lt_or_ge c.n (Ratio.needed c) with hn|hn
  · exact (short_bound (hp.trans hc) hn).trans_le (le_max_left _ _)
  have h : 2 ≤ (P:ℝ) := by exact_mod_cast hp
  have hs : (P:ℝ)-1 ≤ (c.p:ℝ)-1 := by
    have hpc : (P:ℝ) ≤ c.p := by exact_mod_cast hc
    linarith
  refine (full_bound (hp.trans hc) hn).trans_le (le_trans ?_ (le_max_right _ _))
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith))
    (pow_le_pow_left₀ (by linarith) hs 2)

theorem four (hp : 2 ≤ c.p) : normalized c < 4 := by
  have h := ceiling (le_refl 2) hp
  norm_num [max_def] at h ⊢
  exact h

theorem one (hp : 3 ≤ c.p) : normalized c < 1 := by
  have h := ceiling (by decide : 2 ≤ 3) hp
  norm_num [max_def] at h ⊢
  exact h

theorem half_all (hp : 4 ≤ c.p) : normalized c < 1/2 := by
  have h := ceiling (by decide : 2 ≤ 4) hp
  norm_num [max_def] at h ⊢
  exact h

end Patterns.Weighted.FixedRate
