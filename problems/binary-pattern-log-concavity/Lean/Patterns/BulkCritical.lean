import Patterns.BulkFirst
import Patterns.BulkUpper

/-! The activity threshold for any allowed set of pattern sizes.
The value 1 is not adjoined to the set of profile values in the
contact theorem. Its occurrence at the threshold is literal. -/

noncomputable section
namespace Patterns.Density.Barrier
open Set

def critical (p : ℕ) := onset {p} 1
def firstWeight (P : ℕ) := onset (Ici P) 1

variable {S : Set ℕ} {p P : ℕ} {z h : ℝ}

theorem attainable : (hit S 1).Nonempty ↔ ∃ p ∈ S, 14 ≤ p := by
  constructor
  · rintro ⟨z,hz,p,hp,hp',x,hx,he⟩
    refine ⟨p,hp,?_⟩
    by_contra! h
    exact he.not_gt (short_profile hp' (by omega) hx.1 hx.2 hz)
  rintro ⟨p,hp,hl⟩
  have hp' : 0 < p := by omega
  have hx : (0:ℝ) < 1/101 := by norm_num
  exact ⟨_,witness_pos hp' hx (by norm_num),p,hp,hp',_,⟨hx,by norm_num⟩,
    (long_profile hl hx le_rfl).le⟩

theorem first_contact (hh : h ≤ 1) (hs : (hit S h).Nonempty) (hz : 0 < z) :
    IsLeast {v | ∃ p ∈ S, 0 < p ∧ ∃ x ∈ Ioo 0 1, profile p x z = v} h ↔ z = onset S h := by
  refine ⟨fun hl => ?_,by rintro rfl; exact touch hh hs⟩
  obtain ⟨p,hp,hp',x,hx,he⟩ := hl.1
  have hi := (first hh hs).2 ⟨hz,p,hp,hp',x,hx,he.le⟩
  refine (hi.eq_of_not_lt ?_).symm
  intro ht
  obtain ⟨q,hq,hq',y,hy,hu⟩ := (strict_iff hh hs hz).mp ht
  exact hu.not_ge (hl.2 ⟨q,hq,hq',y,hy,rfl⟩)

theorem fixed (hp : 14 ≤ p) (hz : 0 < z) :
    ((∀ x ∈ Ioo 0 1, 1 < profile p x z) ↔ z < critical p) ∧
    (IsLeast ((fun x => profile p x z) '' Ioo 0 1) 1 ↔ z = critical p) ∧
    ((∃ x ∈ Ioo 0 1, profile p x z < 1) ↔ critical p < z) := by
  have hp' : 0 < p := by omega
  have hs : (hit {p} 1).Nonempty := attainable.mpr ⟨p,mem_singleton p,hp⟩
  unfold critical
  refine ⟨?_,?_,?_⟩
  · rw [← not_le,← hit_iff le_rfl hs]
    simp [hit,hz,hp']
  · rw [← first_contact le_rfl hs hz]
    simp [hp',Set.image]
  · rw [strict_iff le_rfl hs hz]
    simp [hp']

theorem bracket (hp : 300000 ≤ p) : bound p < critical p ∧ critical p < 73*(p:ℝ)^2 := by
  have hp' : 0 < p := by omega
  have hz : 0 < 73*(p:ℝ)^2 := by positivity
  have hs : (hit {p} 1).Nonempty := attainable.mpr ⟨p,mem_singleton p,by omega⟩
  obtain ⟨ht,q,hq,hq',x,hx,he⟩ := (first le_rfl hs).1
  rw [mem_singleton_iff] at hq
  subst q
  exact ⟨dip_bound hp' hx.1 hx.2 ht he,(fixed (by omega : 14 ≤ p) hz).2.2.mp
    (long_dip hp le_rfl)⟩

end Patterns.Density.Barrier
