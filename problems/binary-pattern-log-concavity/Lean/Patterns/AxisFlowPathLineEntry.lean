import Patterns.AxisFlowPathLineSlack

/-!
# A comparison at every admissible row

At four slots with a boundary the free degree is at most four, so a track with at most three slots suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton WideRow

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem Table.entry {f : Bool} (h : Table p m.z e b) (hp : 4 ≤ p) (hk : 4 ≤ k)
    (hz : 1 ≤ m.z) (hb : b ≤ 2) (hg : e=true → b=0 ∧ 4 ≤ m.z)
    (he : m.boundary=(f.toNat:ℝ)) (hf : f=true → s ≤ k)
    (hr : k ≤ r) (hrk : r ≤ k+1) (hl : r ≤ s+1)
    (hs : s ≤ k+1) (hn : r-1+s ≤ n) (hu : 0 < entryAt m p n r s) :
    2/3-4*m.z/27 < ((k:ℝ)+1)*(1-
      entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)/entryAt m p n r s^2) := by
  by_cases hm : r=4 → f=false
  · have hd := (h.budget k s).diagonal (by omega) hs hrk (by omega) (by omega) hl hn hu
    refine calculate (by norm_num : (0:ℝ) < 10) hu (Nat.cast_nonneg _) ?_ hd
      (fixed h.smooth hp hm hz he hk hr hl)
    apply main_slack (by exact_mod_cast hk) (Nat.cast_nonneg _) hz
    cases e
    · exact .inl (by exact_mod_cast (show price false b k s ≤ k+3 by simp [price]; omega))
    obtain ⟨ha,hw⟩ := hg rfl
    exact .inr ⟨by exact_mod_cast (show price true b k s ≤ 2*k+1 by simp [price]; omega),hw⟩
  have h₁ : r=4 := by by_contra hx; exact hm (fun h => (hx h).elim)
  have h₂ : f=true := by cases f; exact (hm (fun _ => rfl)).elim; rfl
  have h₃ := hf h₂
  have h₄ : k=4 := by omega
  subst k
  have hd := (h.budget 3 s).diagonal (by omega) (by omega) (by omega)
    (by omega) (by omega) hl hn hu
  have hx : 5*(32/5:ℝ) ≤ 8*p := by
    linarith only [show (4:ℝ) ≤ p by exact_mod_cast hp]
  refine calculate (by norm_num : (0:ℝ) < 32/5) hu (Nat.cast_nonneg _) ?_ hd
    (scaled_error h.smooth hp (by norm_num) hx hz he hk hr hl)
  norm_num only [Nat.cast_ofNat]
  apply small_slack hz
  cases e
  · exact .inl (by exact_mod_cast (show price false b 3 s ≤ 6 by simp [price]; omega))
  obtain ⟨ha,hw⟩ := hg rfl
  exact .inr ⟨by exact_mod_cast (show price true b 3 s ≤ 7 by simp [price]; omega),hw⟩

end PathLine

end Patterns.Weighted.AxisFlow
