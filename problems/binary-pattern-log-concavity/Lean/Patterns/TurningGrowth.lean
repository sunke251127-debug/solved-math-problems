import Patterns.TurningPositions

/-!
# Inverting a sequence of cut points

For either convention at a tie, the chosen n satisfies
r n ≤ z ≤ r (n-1) once z is sufficiently close to the root.
Consequently n (z-t) has the same limit as n (r n-t).
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Filter Topology Set

variable {t d b z : ℝ} {N n : ℕ} {r : ℕ → ℝ} {f : ℝ → ℕ}

namespace Cuts

theorem grows (h : Cuts t d N r b)
    (hs : ∀ᶠ z in 𝓝[>] t, Bracket N r z (f z)) : Tendsto f (𝓝[>] t) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  let M := max n N
  have ht := (h.inside M (le_max_right _ _)).1
  filter_upwards [hs,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with z hz he
  by_contra! hl
  have hl' : f z < M := hl.trans_le (le_max_left n N)
  exact (show z < r M from he).not_ge ((h.anti _ hz.large M hl').le.trans hz.lower)

theorem scaled (h : Cuts t d N r b)
    (hs : ∀ᶠ z in 𝓝[>] t, Bracket N r z (f z)) :
    Tendsto (fun z => (f z:ℝ)*(z-t)) (𝓝[>] t) (𝓝 b) := by
  have hg := h.grows hs
  have hp : Tendsto (fun z => f z - 1) (𝓝[>] t) atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop (n+1))] with z hz
    exact Nat.le_sub_one_of_lt hz
  have hu := (h.displacement.comp hp).add ((h.limit.comp hp).sub
    (tendsto_const_nhds (x:=t)))
  rw [sub_self,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.displacement.comp hg) hu
  · filter_upwards [hs] with z hz
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.lower t) (Nat.cast_nonneg _)
  filter_upwards [hs,hg.eventually (eventually_gt_atTop N)] with z hz he
  change (f z:ℝ)*(z-t) ≤ ((f z-1:ℕ):ℝ)*(r (f z-1)-t) + (r (f z-1)-t)
  have hl := hz.upper (f z-1) (by omega) (by omega)
  calc
    _ ≤ (f z:ℝ)*(r (f z-1)-t) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_sub (by omega : 1 ≤ f z), Nat.cast_one]; ring

end Cuts

-- The length functions are total. We only use them on the right of t.
open Classical in
def firstLength (N : ℕ) (r : ℕ → ℝ) (z : ℝ) : ℕ :=
  if h : ∃ n, Hit N r z n then h.choose else N

open Classical in
def bestLength (N : ℕ) (r : ℕ → ℝ) (z : ℝ) : ℕ :=
  if h : ∃ n, Turn N r z n then h.choose else N

theorem Cuts.first (h : Cuts t d N r b) (hz : t < z) :
    Hit N r z (firstLength N r z) := by
  have he := (h.hit hz).exists
  rw [firstLength,dif_pos he]
  exact he.choose_spec

theorem Cuts.best (h : Cuts t d N r b) (hz : t < z) :
    Turn N r z (bestLength N r z) := by
  have he := (h.turn hz).exists
  rw [bestLength,dif_pos he]
  exact he.choose_spec

theorem Cuts.first_asymptotic (h : Cuts t d N r b) :
    Tendsto (fun z => (firstLength N r z:ℝ)*(z-t)) (𝓝[>] t) (𝓝 b) :=
  h.scaled (eventually_of_mem self_mem_nhdsWithin fun _ hz => (h.first hz).toBracket)

theorem Cuts.best_asymptotic (h : Cuts t d N r b) :
    Tendsto (fun z => (bestLength N r z:ℝ)*(z-t)) (𝓝[>] t) (𝓝 b) :=
  h.scaled (eventually_of_mem self_mem_nhdsWithin fun _ hz => (h.best hz).toBracket)

end Patterns.Weighted.Turning
