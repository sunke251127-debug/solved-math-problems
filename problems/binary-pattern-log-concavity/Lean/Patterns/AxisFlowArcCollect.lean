import Patterns.AxisFlowArcBlend

/-!
# Extracting a centered triple at one radius

The neighboring integrands carry the geometric
scale and its inverse. The middle integrand is
unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def ArcPanel.collect (c : Center) (z x : ℝ) (F : ℕ → ℂ → ℂ) : ArcTriple :=
  let L := F (c.k-1)
  let M := F c.k
  let R := F (c.k+1)
  ⟨A.extract c z M,
    A.extract c z (arcBlend L M R (-x^2*A.scale/2) (x^2) (-x^2/A.scale/2)),
    A.extract c z (arcBlend L M R (-x*A.scale/2) 0 (x/A.scale/2))⟩

theorem ArcPanel.collect_eq {f g₁ h : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    {g : ℕ → ℝ} (c : Center) (hz : 0 ≤ z)
    (hl : ArcSeries f (F (c.k-1))) (hm : ArcSeries g₁ (F c.k))
    (hr : ArcSeries h (F (c.k+1)))
    (he : A.reading c z (c.k-1) (F (c.k-1)) = g (c.k-1))
    (ht : A.reading c z c.k (F c.k) = g c.k)
    (hu : A.reading c z (c.k+1) (F (c.k+1)) = g (c.k+1)) (x : ℝ) :
    A.collect c z x F = arcTriple c.k x g := by
  have ha := A.scale_pos
  have h₁ : A.scale^c.k/A.scale^(c.k-1) = A.scale := by
    rw [div_eq_iff (pow_pos ha _).ne',← pow_succ',Nat.sub_add_cancel c.hk]
  have h₂ : A.scale^c.k/A.scale^(c.k+1) = 1/A.scale := by
    rw [pow_succ]
    field_simp
  have h₀ : A.scale^c.k/A.scale^c.k = 1 := div_self (pow_pos ha _).ne'
  change A.scale^c.k/A.scale^(c.k-1)*A.extract c z (F (c.k-1)) = _ at he
  change A.scale^c.k/A.scale^c.k*A.extract c z (F c.k) = _ at ht
  change A.scale^c.k/A.scale^(c.k+1)*A.extract c z (F (c.k+1)) = _ at hu
  rw [h₁] at he
  rw [h₀,one_mul] at ht
  rw [h₂] at hu
  simp only [ArcPanel.collect,arcTriple,A.extract_blend hl hm hr c hz,← he,← ht,← hu]
  congr 1 <;> ring

end Patterns.Weighted.AxisFlow
