import Patterns.AxisFlowPathPairsSegment

/-!
# Grouping the factors of every path

Pair the extreme remaining angles. An even path with an odd number of factors sets aside its smallest parameter first. An odd path can leave its middle parameter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

theorem Segment.arrange (h : Segment n i m P) (hs : n+2 ≤ 4*i+2*m)
    (he : 2 ≤ m → n ≤ 5 → n+3 ≤ 4*i+2*m) (ho : m%2=1 → n+3 ≤ 4*i+2*m) :
    Grouped 2 m P := by
  induction m using Nat.strong_induction_on generalizing i P with
  | h m ih =>
    have ha := h.first
    have hb := h.last
    match m with
    | 0 => exact .inl ⟨[],.nil,rfl,h.zero⟩
    | 1 =>
      obtain ⟨Q,hq,hr⟩ := h.left
      have := ho rfl
      refine .inr ⟨value n i,[],(value_pos ha (by omega)).le,middle (by omega) (by omega),
        .nil,rfl,?_⟩
      rw [hq,hr.zero]
      rfl
    | m+2 =>
      obtain ⟨Q,hq,hr⟩ := h.left
      obtain ⟨R,hr',ht⟩ := hr.right
      rw [hq,hr']
      have hh := ih m (by omega) ht (by omega)
        (by intro _ hk; have := he (by omega) hk; omega) (by intro hk; have := ho (by omega); omega)
      exact hh.attach (value_pos ha (by omega : i ≤ n/2)).le
        (value_pos (by omega : 1 ≤ i+1+m) (by omega : i+1+m ≤ n/2)).le
        (pair_bound ha (by omega) (by omega) (by omega) (by intro hk; have := he (by omega) hk; omega))

theorem odd (m : ℕ) : Grouped 2 m (path (2*m+1)) := by
  have h := Segment.start (2*m+1)
  rw [show (2*m+1)/2=m by omega] at h
  exact h.arrange (by omega) (by omega) (by omega)

theorem even (m : ℕ) : Grouped 1 m (path (2*m)) := by
  have h := Segment.start (2*m)
  rw [show 2*m/2=m by omega] at h
  by_cases hm : m%2=0
  · exact .inl ((h.arrange (by omega) (by omega) (by omega)).even hm)
  rcases m with _|m
  · omega
  obtain ⟨Q,hq,h'⟩ := h.right
  obtain ⟨w,hw,hl,hp⟩ := (h'.arrange (by omega) (by omega) (by omega)).even (by omega)
  rw [add_comm 1 m] at hq
  refine .inr ⟨value (2*(m+1)) (m+1),w,(value_pos (by omega) (by omega)).le,
    last (by omega),hw,by omega,?_⟩
  rw [hq,hp]
  rfl

end PathPairs

end Patterns.Weighted.AxisFlow
