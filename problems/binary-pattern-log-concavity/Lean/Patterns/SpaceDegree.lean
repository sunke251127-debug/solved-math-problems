import Patterns.SpaceLimit
import Patterns.FiniteAxisSupport

/-!
# A positive row has a highest supported coefficient

All support tests below refer to the integer lengths and indices
of the original word. At p≥2 the constant coefficient suffices
to prove nonemptiness, including for the lower neighbor at k=1.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Set

variable {P K k m i : ℕ} {c : Center} {z : ℝ}

structure Top (c : Center) (k m : ℕ) : Prop where
  pos : 0 < coeff c k m
  bound : atMost c k m

theorem Top.unique (hm : Top c k m) (hi : Top c k i) : m = i := by
  rcases lt_trichotomy m i with h|h|h
  · exact (hi.pos.ne (hm.bound i h).symm).elim
  · exact h
  exact (hm.pos.ne (hi.bound m h).symm).elim

theorem constant_pos (hp : 2 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z k) :
    0 < coeff c k 0 := by
  have h := (c.support_fixed hz hp k).mp hi
  have hn := c.hn
  rw [coeff_iff c hp]
  cases hb : c.base <;> cases hs : c.start <;>
    simp [hb,hs,boundary,rowShift,degreeShift] at h ⊢ <;> (first | omega | split <;> omega)

theorem top_exists (hp : 2 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z k) :
    ∃ m, Top c k m := by
  let S := {i : ℕ | 0 < coeff c k i}
  have hf : S.Finite := by
    apply (finite_Iic (k+rowShift c)).subset
    intro i he
    have := ((coeff_iff c hp k i).mp he).1
    exact mem_Iic.mpr (by omega)
  obtain ⟨m,hm,hh⟩ := Set.exists_max_image S id hf ⟨0,constant_pos hp hz hi⟩
  refine ⟨m,hm,fun i h => le_antisymm ?_ (term_nn _ _ _ _ _ _ _)⟩
  exact not_lt.mp fun he => h.not_ge (hh i he)

theorem neighbors (hp : 2 ≤ c.p) (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) :
    ∃ l m u, Top c (c.k-1) l ∧ Top c c.k m ∧ Top c (c.k+1) u := by
  have hi := FiniteAxis.upper_row hz hg
  have hh := (c.support_fixed hz hp _).mp hi
  obtain ⟨l,hl⟩ := top_exists hp hz ((c.support_fixed hz hp (c.k-1)).mpr (by omega))
  obtain ⟨m,hm⟩ := top_exists hp hz ((c.support_fixed hz hp c.k).mpr (by omega))
  obtain ⟨u,hu⟩ := top_exists hp hz hi
  exact ⟨l,m,u,hl,hm,hu⟩

theorem Top.room (hm : Top c k m) (hp : 2 ≤ c.p) :
    2*m ≤ k+rowShift c ∧ k+degreeShift c+(k+rowShift c)+(c.p-2)*m ≤ c.n := by
  obtain ⟨hr,hn⟩ := (coeff_iff c hp k m).mp hm.pos
  exact ⟨hr,by omega⟩

theorem Top.full (hm : Top c k m) (hp : 2 ≤ c.p) (hi : 2*m+2 ≤ k+rowShift c) :
    c.n < k+degreeShift c+(k+rowShift c)+(c.p-2)*m+(c.p-2)+
      (if 2*m+2=k+rowShift c then boundary c else 0) := by
  by_contra! h
  have hh : 0 < coeff c k (m+1) := by
    rw [coeff_iff c hp,Nat.mul_succ,Nat.mul_succ]
    exact ⟨hi,by omega⟩
  exact hh.ne (hm.bound _ (Nat.lt_succ_self m)).symm

end Patterns.Weighted.Space
