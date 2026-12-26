import Patterns.JointEven
import Patterns.JointOdd

/-!
# Identifying every fixed column attaining the reference

At activity at least one there is at most one active column, up to
the split of the two runs. There may be none when the scale branch
is strictly smaller than the first odd branch.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Family Low

variable {Z : ℝ} (w : Family Z) {P K k : ℕ}

private theorem scale_order (h : K ≤ k) : scale 1 K ≤ scale 1 k := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (scale_strict h).le

private theorem orientation (hP : 1 ≤ P) (hK : 1 ≤ K)
    (hl : P ≤ w.a+w.b) (hk : K ≤ k) (hz : 1 ≤ w.z)
    (he : column w.model (w.correction false) k = reference P K w.z) :
    w.base = true ∧ w.start = true ∧ k%2 = 1 := by
  rcases (show (k+w.model.rowShift)%2=0 ∨ (k+w.model.rowShift)%2=1 by omega) with he'|ho
  · have hb : w.model.boundary = 0 ∨ w.model.boundary = 1 := by
      simp only [Family.model]; split <;> simp
    have hd : w.model.degreeShift = 0 ∨
        w.model.degreeShift = 1 ∧ w.model.boundary = 0 := by
      cases h : w.base <;> cases j : w.start <;> simp [Family.model,h,j]
    have hh := even_strict w.model k (hK.trans hk) hz he' hb hd
    exact (hh.not_ge (he.le.trans ((min_le_left _ _).trans (scale_order hk)))).elim
  have hd : w.model.degreeShift ≠ 0 :=
    fun h => (other_strict w hP hK hl hk ho h).ne' he
  cases hb : w.base <;> cases hs : w.start <;>
    simp [Family.model,hb,hs] at hd ho ⊢
  exact ho

theorem active (hP : 1 ≤ P) (hK : 1 ≤ K)
    (hl : P ≤ w.a+w.b) (hk : K ≤ k) (hz : 1 ≤ w.z)
    (he : column w.model (w.correction false) k = reference P K w.z) :
    w.base = true ∧ w.start = true ∧ w.a+w.b = P ∧ k = firstOddAtLeast K := by
  obtain ⟨hb,hs,ho⟩ := orientation w hP hK hl hk hz he
  have hz' := zero_lt_one.trans_le hz
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hs]
  have hx : w.model.rowShift = 0 := by simp [Family.model,hb,hs]
  have hu : w.model.boundary = 0 := by simp [Family.model,hb,hs]
  have hc : w.correction false = 1 := by simp [Family.correction,hd]
  have hj : k = firstOddAtLeast K := by
    by_contra h
    have h₁ := firstOddAtLeast_le_of_odd hk ho
    have h₂ := firstOddAtLeast_odd K
    have h₃ := le_firstOddAtLeast K
    obtain ⟨i,hk'⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
    subst k
    have hh := odd_step w.model hx hd hu hz' (k:=i) (by omega)
    have he' := w.envelope_le_column P hP w.z w.hz hl le_rfl K i hK (by omega)
    rw [← reference_eq hP hK w.hz,← he,hc] at he'
    exact hh.not_ge he'
  refine ⟨hb,hs,?_,hj⟩
  by_contra h
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have ht : (P:ℝ) < ((w.a+w.b:ℕ):ℝ) := by exact_mod_cast (hl.lt_of_ne (Ne.symm h))
  have hd' : w.z/((w.a+w.b:ℕ):ℝ)^2 < w.z/(P:ℝ)^2 :=
    div_lt_div_of_pos_left hz' (by positivity) (pow_lt_pow_left₀ ht hp.le (by decide))
  have hg := oddGap_strict (hK.trans hk) (by positivity) hd'
  rw [limit_eq w hb hs rfl rfl ho, reference, ← hj] at he
  exact hg.not_ge (he.le.trans (min_le_right _ _))

theorem active_iff (hP : 1 ≤ P) (hK : 1 ≤ K)
    (hl : P ≤ w.a+w.b) (hk : K ≤ k) (hz : 1 ≤ w.z) :
    column w.model (w.correction false) k = reference P K w.z ↔
      w.base = true ∧ w.start = true ∧ w.a+w.b = P ∧ k = firstOddAtLeast K ∧
        oddGap k (w.z/(P:ℝ)^2) ≤ scale 1 K := by
  constructor
  · intro he
    obtain ⟨hb,hs,hp,rfl⟩ := active w hP hK hl hk hz he
    rw [limit_eq w hb hs hp rfl (firstOddAtLeast_odd K)] at he
    exact ⟨hb,hs,hp,rfl,he.le.trans (min_le_left _ _)⟩
  · rintro ⟨hb,hs,hp,rfl,hu⟩
    rw [limit_eq w hb hs hp rfl (firstOddAtLeast_odd K),reference,min_eq_right hu]

end Patterns.Weighted.Joint
