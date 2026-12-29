import Patterns.AxisFlowLagChart

/-!
# Coverage of the shifted strips

The last strip is unbounded in length. Each of the
two short strips at a change of formula has one
variable left after fixing the width offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

theorem strip_ok {F : ℕ → ℕ → ℤ} (hf : Chartwise h d F)
    (ok : ∀ q ≤ h, ∀ s < Grid.count h q, strip h d F q s=true)
    (hp : 5 ≤ p) (ht : 1 ≤ t) : 0 ≤ F p t := by
  obtain ⟨q,hq,s,hs,x,y,rfl,rfl⟩ := cover h p t (by omega) ht
  have h0 := ok q hq s hs
  let f := fun a b => F (width h q s a b) (time h q s a b)
  have hd {a b : ℕ → ℕ} (ha : Affine a) (hb : Affine b) :
      Degree d (fun n => f (a n) (b n)) := hf _ _ (chart_line hs ha hb)
  have C (k : ℕ) : Affine (fun _ => k) := ⟨0,k,by simp⟩
  have A : Affine (fun n => 2+n) := ⟨1,2,fun n => by ring⟩
  by_cases hz : s=0
  · by_cases he : h=q
    · simp only [strip,if_pos hz,if_pos he] at h0
      have hv : 2 ≤ y := by simp only [width,if_pos he] at hp; omega
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
      have hu : Degree₂ d d (fun a b => f a (2+b)) :=
        ⟨fun b => hd ⟨1,0,by simp⟩ (C (2+b)),fun a => hd (C a) A⟩
      exact signs_nonneg hu h0 x b
    simp only [strip,if_pos hz,if_neg he,Bool.and_eq_true] at h0
    have hv : 2 ≤ x+y := by simp only [width,if_neg he,if_pos hz] at hp; omega
    exact diagonal_region (f:=f) hd h0.1.1 h0.1.2 h0.2 hv
  have he : h ≠ q := by intro he; rw [Grid.count,if_pos he] at hs; omega
  simp only [strip,if_neg hz] at h0
  have hv : 2 ≤ x := by simp only [width,if_neg he,if_neg hz] at hp; omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hv
  have hu := line_nonneg (hd A (C 0)) h0 a
  simpa only [f,width,time,if_neg he,if_neg hz] using hu

end LagGrid

end Patterns.Weighted.AxisFlow
