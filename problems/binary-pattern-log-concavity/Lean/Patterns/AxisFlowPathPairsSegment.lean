import Patterns.AxisFlowPathPairsGrouped

/-!
# Consecutive indices after factor removal

The residual polynomial is normalized at zero. The two endpoint operations keep the listed roots and decrease the degree bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

structure Segment (n i m : ℕ) (P : ℝ[X]) : Prop where
  first : 1 ≤ i
  last : i+m ≤ n/2+1
  normalized : eval 0 P=1
  degree : P.natDegree ≤ m
  roots : ∀ j, i ≤ j → j < i+m → eval (-(1/value n j)) P=0

theorem Segment.start (n : ℕ) : Segment n 1 (n/2) (path n) :=
  ⟨le_rfl,by omega,path_at_zero n,path_degree n,fun _ hi hj => root hi (by omega)⟩

theorem Segment.zero (h : Segment n i 0 P) : P=1 := by
  rw [eq_C_of_natDegree_le_zero h.degree,coeff_zero_eq_eval_zero,h.normalized,map_one]

theorem Segment.left (h : Segment n i (m+1) P) :
    ∃ Q, P=PathSpectrum.factor (value n i)*Q ∧ Segment n (i+1) m Q := by
  have ha := h.first
  have hb := h.last
  obtain ⟨Q,hq,hz,hd⟩ := factor_out (value_pos ha (by omega : i ≤ n/2))
    h.normalized h.degree (h.roots _ le_rfl (by omega))
  refine ⟨Q,hq,by omega,by omega,hz,hd,?_⟩
  intro j hj hj'
  exact keep_root (value_pos (by omega : 1 ≤ j) (by omega : j ≤ n/2))
    (decrease ha (by omega) (by omega)).ne' hq (h.roots j (by omega) (by omega))

theorem Segment.right (h : Segment n i (m+1) P) :
    ∃ Q, P=PathSpectrum.factor (value n (i+m))*Q ∧ Segment n i m Q := by
  have ha := h.first
  have hb := h.last
  obtain ⟨Q,hq,hz,hd⟩ := factor_out (value_pos (by omega : 1 ≤ i+m) (by omega : i+m ≤ n/2))
    h.normalized h.degree (h.roots _ (by omega) (by omega))
  refine ⟨Q,hq,ha,by omega,hz,hd,?_⟩
  intro j hj hj'
  exact keep_root (value_pos (by omega : 1 ≤ j) (by omega : j ≤ n/2))
    (decrease (by omega) hj' (by omega)).ne hq (h.roots j hj (by omega))

end PathPairs

end Patterns.Weighted.AxisFlow
