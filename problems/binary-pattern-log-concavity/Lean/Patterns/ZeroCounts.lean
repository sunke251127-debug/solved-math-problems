import Patterns.PathSupport

/-! When the extra hit is forbidden, a path contains at most one dimer,
which must then be the first edge. -/

noncomputable section
namespace Patterns.EdgePath.Law

theorem zero_row (w : EdgePath.Law) (hz : w.z=0)
    (r : ℕ) (f : ℕ → ℝ) :
    w.value (r+2) f = f (r+2)+w.c*f (r+1) := by
  induction r generalizing f with
  | zero => exact w.value_two f
  | succ r ih =>
    rw [value_step,ih,hz,zero_mul,add_zero]

end Patterns.EdgePath.Law

namespace Patterns.Weighted.Family
open EdgePath.Law

variable (w : Family)

/-- The exceptional first score in direction II has only one left-neighbor
term. All other triples use the same formula throughout. -/
def regular (k : ℕ) : Prop := w.offset=0 ∨ 2 ≤ k+w.model.rowShift

theorem zero_counts (hp : w.a+w.b=1) (hz : w.z=0) (n k : ℕ) (hn : 1 ≤ n)
    (hi : 1 ≤ k+w.model.degreeShift ∨ w.index k ≤ n)
    (ht : w.offset=0 ∨ 1 ≤ k+w.model.rowShift) :
    w.words n k =
      ((n-(k+w.model.rowShift)).choose (k+w.model.degreeShift):ℝ) +
      (if w.offset=0 then 0 else
        ((n-(k+w.model.rowShift)-1).choose (k+w.model.degreeShift):ℝ)) := by
  rw [w.weighted_path_count hp n k hn hi]
  unfold EdgePath.Law.entry index
  have hx : w.pathLaw.z=0 := hz
  generalize k+w.model.degreeShift=s
  generalize k+w.model.rowShift=t at ht ⊢
  by_cases ho : w.offset=0
  · rw [if_pos ho,ho, Nat.add_zero,add_zero]
    have hc : w.pathLaw.c=0 := by simp [pathLaw,hz,ho]
    match t with
    | 0 => rw [value_zero]; rfl
    | 1 => rw [value_one]; rfl
    | j+2 => rw [zero_row _ hx,hc,zero_mul,add_zero]; rfl
  · have hu : w.offset ≤ 1 := by unfold offset; split <;> omega
    have ho' : w.offset=1 := by omega
    have hc : w.pathLaw.c=1 := by simp [pathLaw,ho]
    obtain ⟨i,rfl⟩ : ∃ i,t=i+1 := ⟨t-1,by omega⟩
    rw [if_neg ho,ho',zero_row _ hx,hc,one_mul,add_comm,test,test,
      show n-(i+2)=n-(i+1)-1 by omega]

theorem zero_support (hp : w.a+w.b=1) (hz : w.z=0)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < w.words n k ↔ (k+w.model.rowShift)+(k+w.model.degreeShift) ≤ n := by
  rw [w.weighted_three_support hp n k hn hk,if_neg (by rw [hz]; simp)]
  omega

end Patterns.Weighted.Family
