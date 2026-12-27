import Patterns.RaySeparate
import Patterns.LongPatternSelection

/-!
# Long observations outside the distinguished column

Comparison to the odd branch is sufficient because the reference
is the minimum of two terms. No choice of the active branch is needed
for the positive comparison.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern Filter Topology

variable {P K : ℕ} {t : ℝ} {c : Center}

theorem reference_bound (h : Main P K c) (ht : 0 < t) :
    t*reference P K (1/t) ≤ (compactGap c).val t 0 := by
  have ho : c.k%2 = 1 := by rw [h.2.2.2,firstOddAtLeast_odd]
  rw [odd_at c h.1 h.2.1 ho ht,h.2.2.1,h.2.2.2]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le

theorem limit_zero (c : Center) :
    Tendsto (fun t : ℝ => (compactGap c).val t 0)
      (𝓝 0) (𝓝 ((compactGap c).val 0 0)) := by
  have aux (f : Fraction) (h : atPair 0 0 f.bot ≠ 0) :
      Tendsto (fun t : ℝ => f.val t 0) (𝓝 0) (𝓝 (f.val 0 0)) := by
    have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have he := (f.continuousAt h).tendsto.comp ht
    simp only [Function.comp_def] at he
    exact he
  exact aux (compactGap c) (regular_zero c)

theorem other_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hx : ¬Main P K c) :
    ∀ᶠ x in around 0, 0 < x.1 →
      reference P K (1/x.1) < trial c (1/x.1) x.2 := by
  let d := target P K hp hk
  have hd : Main P K d := target_main hp hk
  have h₁ : Tendsto (fun x : ℝ × ℕ => (compactGap d).val x.1 0)
      (around 0) (𝓝 ((compactGap d).val 0 0)) := by
    have he := (limit_zero d).comp (show Tendsto Prod.fst (around 0) (𝓝 0) from tendsto_fst)
    simp only [Function.comp_def] at he
    exact he
  have h₂ := (compactGap c).joint (regular_zero c)
  have hlt := (main_value hd).trans_lt (separate hp hc hx)
  filter_upwards [Ray.supported c,h₁.eventually_lt h₂ hlt] with x hs he ht
  have hu := (reference_bound hd ht).trans_lt he
  rw [(hs ht).2] at hu
  exact lt_of_mul_lt_mul_left hu ht.le

theorem shorten_of_tail
    (h : ∀ᶠ x in around 0, 0 < x.1 →
      reference P K (1/x.1) < trial c (1/x.1) x.2) :
    ∃ N, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Shortens P K c N (1/t) := by
  obtain ⟨N,hN⟩ := Joint.rectangle
    (p:=fun t n => 0 < t → reference P K (1/t) < trial c (1/t) n) h
  refine ⟨N,?_⟩
  filter_upwards [hN] with t hh ht n hn _ he
  exact (he.not_gt (hh n hn.le ht)).elim

end Patterns.Weighted.Ray
