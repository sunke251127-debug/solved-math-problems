import Meaning
import Cases
import Result

namespace Hex.Honey
open Cases

theorem bases {r : ℕ} (hr : r < 4) : ∃ P, Ready P (22+9*r) (3+r) 0 := by
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,start3⟩
  · exact ⟨_,start4⟩
  · exact ⟨_,start5⟩
  · exact ⟨_,start6⟩

/-- Arbitrary k at least three. There are no input diagrams, posets,
matchings, orientations, shape certificates or witnesses to supply. -/
theorem build_exact (k : ℕ) (hk : 3 ≤ k) :
    ∃ P : Patch, Ready P (sizeFormula k) k 0 := by
  let n := (k-3)/4
  let r := (k-3)%4
  have hr : r<4 := Nat.mod_lt _ (by decide)
  obtain ⟨Q,b⟩ := bases hr
  obtain ⟨P,d⟩ := repeat35 b more n
  have f := ceil_formula hk
  have e : 22+9*r+35*n=sizeFormula k := by unfold n r;omega
  have u : 3+r+4*n=k := by unfold n r;omega
  rw [e,u] at d
  exact ⟨P,d⟩

theorem actual_upper (k : ℕ) (hk : 3 ≤ k) :
    ∃ P : Patch, Disk P.C (sizeFormula k) ∧ Perfect P ∧
      (∃ A : Finset Pt, A.card=sizeFormula k ∧ ∀ p, p ∈ A ↔ P.C p) ∧
      ∀ a, Witness P.C a ↔ k ≤ a := by
  obtain ⟨P,r⟩ := build_exact k hk
  exact ⟨P,r.disk,r.perfect,r.disk.size,r.threshold⟩

end Hex.Honey
