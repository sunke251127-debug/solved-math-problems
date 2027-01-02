import Patterns.FixedRateLow
import Patterns.FixedRateSwitch

/-!
# The sharp large-weight constant and all cases of equality

Take the limit at each fixed center before forming the
supremum. The result does not interchange an infimum
with a limit. Width six is the only attained case.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis

variable {P K : ℕ} {c : Center}

def optimum (P K : ℕ) : ℝ :=
  if P=4 ∨ P=5 then 1/2
  else if P=6 ∧ K ≤ 11 then eight (max 6 K)
  else cap P

theorem at_optimum (hK : K ≤ 11) : optimum 6 K = eight (max 6 K) := by
  rw [optimum,if_neg (by decide),if_pos ⟨rfl,hK⟩]

theorem strict_or_at (hp : 2 ≤ P) (hc : c.fits P K) :
    normalized c < optimum P K ∨ (P=6 ∧ K ≤ 11 ∧ At K c) := by
  unfold optimum
  split
  · exact .inl (half_all ((by omega : 4 ≤ P).trans hc.1))
  split
  · rename_i hh
    obtain ⟨rfl,hK⟩ := hh
    exact (before_switch hK hc).imp_right fun h => ⟨rfl,hK,h⟩
  left
  by_cases hl : P ≤ 3
  · exact low_lt hp hl hc.1
  exact after_switch (by omega) (by omega) hc

theorem best_lub (hp : 2 ≤ P) (K : ℕ) : IsLUB (values P K) (optimum P K) := by
  constructor
  · rintro _ ⟨c,h,_,rfl⟩
    rcases strict_or_at hp h with he|⟨rfl,hK,hc⟩
    · exact he.le
    rw [hc.value.2.2,at_optimum hK]
  intro u hu
  unfold optimum
  split
  · exact (half_lub (by omega : 4 ≤ P) (by omega) K).2 hu
  split
  · rename_i hh
    obtain ⟨rfl,_⟩ := hh
    exact hu (eight_mem K)
  exact cap_lower hp hu

theorem best_iff (hp : 2 ≤ P) (hc : c.fits P K) :
    normalized c = optimum P K ↔ P=6 ∧ K ≤ 11 ∧ At K c := by
  constructor
  · intro he
    exact (strict_or_at hp hc).resolve_left he.not_lt
  rintro ⟨rfl,hK,h⟩
  rw [h.value.2.2,at_optimum hK]

theorem attained_iff (hp : 2 ≤ P) (K : ℕ) :
    optimum P K ∈ values P K ↔ P=6 ∧ K ≤ 11 := by
  constructor
  · rintro ⟨c,h,_,he⟩
    obtain ⟨hi,hK,_⟩ := (best_iff hp h).mp he.symm
    exact ⟨hi,hK⟩
  rintro ⟨rfl,hK⟩
  rw [at_optimum hK]
  exact eight_mem K

end Patterns.Weighted.FixedRate
