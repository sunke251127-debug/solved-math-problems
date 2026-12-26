import Patterns.LocalTube
import Patterns.LocalObstruction

/-!
# A strict separation from the density is pointwise

The only extra hypothesis here is a finite improvement at a
minimizing interior radius when the bulk value does not exceed
the reference. No uniformity of a correction term is required.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Joint Axis Set Filter Topology

/-- Only the case h ≤ D needs a finite witness. At h = 1 the reference is strict. -/
def Improvement (P K : ℕ) (z : ℝ) :=
  ∀ p ∈ candidates P z, ∀ x ∈ radii p z, profile p x z = bulk P z →
    bulk P z ≤ reference P K z → ∃ y ∈ values P K z, y < bulk P z

def Separated (P K : ℕ) (z : ℝ) :=
  reference P K z < bulk P z ∨ ∃ y ∈ values P K z, y < bulk P z

variable {P K p : ℕ} {t z x : ℝ}

theorem below_one (P K : ℕ) (z : ℝ) : reference P K z < 1 := by
  simpa using reference_lt P K 0 z

theorem bulk_one (hp : 1 ≤ P) (hz : 0 < z)
    (ht : 16*z ≤ (max 16 ((P:ℝ) + 2))^2) : bulk P z = 1 := by
  apply (bulk_le_one hp hz).eq_of_not_lt
  intro hd
  obtain ⟨p,⟨hp',hl,he⟩,_⟩ := bulk_dip hp hz hd
  have hlo : (14:ℝ) ≤ p := by exact_mod_cast hl
  have hhi : (P:ℝ) ≤ p := by exact_mod_cast hp'
  have hh : max 16 ((P:ℝ) + 2) ≤ (p:ℝ)+2 := max_le (by linarith) (by linarith)
  exact he.not_ge (ht.trans (pow_le_pow_left₀ (by positivity) hh 2))

theorem separated_small (hp : 1 ≤ P) (K : ℕ) (hz : 0 < z)
    (ht : 16*z ≤ (max 16 ((P:ℝ) + 2))^2) : Separated P K z :=
  .inl ((below_one P K z).trans_eq (bulk_one hp hz ht).symm)

theorem separated_iff (hp : 1 ≤ P) (hz : 0 < z) :
    Separated P K z ↔ Improvement P K z := by
  constructor
  · intro h _ _ _ _ _ hl
    exact h.resolve_left hl.not_gt
  intro h
  rcases lt_or_ge (reference P K z) (bulk P z) with he|he
  · exact .inl he
  obtain ⟨p,hp',x,hx,hh⟩ := bulk_dip hp hz (he.trans_lt (below_one P K z))
  exact .inr (h p hp' x hx hh he)

theorem Separated.strict (h : Separated P K z) (hv : z ∈ valid P K) :
    reference P K z < bulk P z := by
  rcases h with he|⟨y,hy,hl⟩
  · exact he
  exact (hv.2.1 hy).trans_lt hl

/-- A negative first correction along one sequence suffices. -/
theorem improvement_of_limit {a : ℝ} (ha : a < 0) {g : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, g n ∈ values P K t)
    (hl : Tendsto (fun n : ℕ => n * (g n - bulk P t)) atTop (𝓝 a)) :
    Separated P K t := by
  obtain ⟨n,hn,he⟩ := (hg.and (hl.eventually (gt_mem_nhds ha))).exists
  exact .inr ⟨g n,hn,lt_of_not_ge fun hx => he.not_ge
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx))⟩

end Patterns.Weighted.LocalAxis
