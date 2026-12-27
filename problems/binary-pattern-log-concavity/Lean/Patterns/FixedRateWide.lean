import Patterns.FixedRateScore
import Patterns.FixedRateFlat
import Patterns.FixedRatePositive

/-!
# Every short center of width at least six except one family

No restriction on the retained score is needed. A short
center can exceed 4/p² only at width six, middle degree
zero and the second remainder.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint Recovery

variable {m v : ℕ} {c : Center}

theorem positive_counts (hp : 6 ≤ c.p) (h : Space.Strip c m v) (hm : 1 ≤ m) :
    (c.k+1)*Space.left c m v*Space.right c m v*((c.k+2)*c.p^2) <
      4*(Space.center c m v)^2 := by
  let q := c.k+rowShift c-2*m
  let N := q+m
  let T := height c m
  have hr := h.slots
  have hd := (shifts c).1
  have hq : 3 ≤ q := by unfold q; omega
  have hn : N = q+m := rfl
  have hk : c.k ≤ N+m := by unfold N q; omega
  have ht : 2*N-1 ≤ T := by unfold N T q height; omega
  have hw := Space.boundary_le c
  apply positive_integer hp hq hm hn hk ht h.side h.room rfl
  · have he := (bracket (s:=c.k-1+degreeShift c) (r:=c.k-1+rowShift c) (i:=m+1)
      hw (by omega) v).2
    rw [show c.k-1+rowShift c-(m+1)=N-2 by unfold N q; omega,
      show c.k-1+degreeShift c+(c.k-1+rowShift c-2*(m+1))=T-4 by unfold T height; omega] at he
    exact he
  · have he := (bracket (s:=c.k+degreeShift c) (r:=c.k+rowShift c) (i:=m)
      hw (by omega) (c.p-4+v)).1
    rw [show c.k+rowShift c-1-m=N-1 by unfold N q; omega] at he
    exact he
  have he := (bracket (s:=c.k+1+degreeShift c) (r:=c.k+1+rowShift c) (i:=m)
    hw (by omega) (c.p-4+v-2)).2
  rw [show c.k+1+rowShift c-m=N+1 by unfold N q; omega,
    show c.k+1+degreeShift c+(c.k+1+rowShift c-2*m)=T+2 by unfold T height; omega] at he
  exact he

theorem strip_lt (hp : 6 ≤ c.p) (h : Space.Strip c m v)
    (he : c.p=6 → m=0 → v=1 → c.k ≤ 3) : normalized c < 4/(c.p:ℝ)^2 := by
  have hi : (c.k+1)*Space.left c m v*Space.right c m v*((c.k+2)*c.p^2) <
      4*(Space.center c m v)^2 := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · exact flat_integer h hp (fun h₁ => he h₁ rfl)
    exact positive_counts hp h hm
  let L := Space.left c m v
  let M := Space.center c m v
  let R := Space.right c m v
  have hx : ((c.k:ℝ)+1)*L*R*((c.k+2)*(c.p:ℝ)^2) < 4*(M:ℝ)^2 := by exact_mod_cast hi
  have hm : 0 < (M:ℝ) := h.center.2 ▸ h.center.1.pos
  have hp' : 0 < (c.p:ℝ) := by exact_mod_cast c.hp
  rw [of_limit (by omega : 2 ≤ c.p) h.limit,Space.speed,h.left.2,h.center.2,h.right.2]
  change ((c.k:ℝ)+2)*(((c.k:ℝ)+1)*L*R/(M:ℝ)^2) < 4/(c.p:ℝ)^2
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hx]

theorem wide (hp : 6 ≤ c.p) (hn : c.n < Ratio.needed c) :
    normalized c < 4/(c.p:ℝ)^2 ∨ (c.p=6 ∧ Space.Strip c 0 1 ∧ 4 ≤ c.k) := by
  rcases short_limit (by omega : 2 ≤ c.p) hn with h|⟨m,v,h⟩
  · left
    rw [of_limit (by omega : 2 ≤ c.p) h,mul_zero]
    have : 0 < (c.p:ℝ) := by exact_mod_cast c.hp
    positivity
  by_cases he : c.p=6 ∧ m=0 ∧ v=1 ∧ 4 ≤ c.k
  · obtain ⟨hw,rfl,rfl,hk⟩ := he
    exact .inr ⟨hw,h,hk⟩
  exact .inl (strip_lt hp h (by omega))

end Patterns.Weighted.FixedRate
