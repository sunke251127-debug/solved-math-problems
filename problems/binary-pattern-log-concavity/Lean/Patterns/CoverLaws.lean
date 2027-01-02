import Patterns.CoverSearch
import Patterns.RayGlobal

/-!
# The full last branch and the global obstruction to finitely many formulas

The score bound in the final-ray results is obtained from the
large-weight estimate alone. The all-weight comparison below
uses a global score bound. Its rational functions may have real
coefficients and each weight may use a different member.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint CriticalOrder LongPattern Filter Topology Set

variable {P K J : ℕ}

def FiniteFormulas (P K : ℕ) :=
  ∃ S : Set Branch, S.Finite ∧ ∀ z : ℝ, 0 ≤ z → ∃ f ∈ S,
    f.den.eval z ≠ 0 ∧ IsGLB (values P K z) (f.value z)

def FixedTable (P K J : ℕ) :=
  ∃ N, ∀ z : ℝ, 0 ≤ z → ∃ y, IsGLB (values P K z) y ∧
    IsLeast (candidates P K J N z) y

theorem Global.formulas (h : Global P K J) : FiniteFormulas P K ↔ Ray.FiniteLaws P K J := by
  constructor
  · rintro ⟨S,hs,he⟩
    refine ⟨S,hs,fun z hz => ?_⟩
    obtain ⟨f,hf,hd,hg⟩ := he z hz
    exact ⟨f,hf,hd,(h.2 z hz).glb.mpr hg⟩
  rintro ⟨S,hs,he⟩
  refine ⟨S,hs,fun z hz => ?_⟩
  obtain ⟨f,hf,hd,hg⟩ := he z hz
  exact ⟨f,hf,hd,(h.2 z hz).glb.mp hg⟩

theorem Global.table (h : Global P K J) : FixedTable P K J ↔ Ray.OneTable P K J := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,fun z hz => ?_⟩
    obtain ⟨y,hy,hl⟩ := hN z hz
    exact ⟨y,(h.2 z hz).glb.mpr hy,hl⟩
  rintro ⟨N,hN⟩
  refine ⟨N,fun z hz => ?_⟩
  obtain ⟨y,hy,hl⟩ := hN z hz
  exact ⟨y,(h.2 z hz).glb.mp hy,hl⟩

theorem Global.finite_iff (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    FiniteFormulas P K ↔ FixedTable P K J := by
  rw [h.formulas,h.table,Ray.finite_iff hp hk h.1]

theorem Global.obstruction (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    {c : Center} (hc : Turning.Target P K c) :
    ¬FiniteFormulas P K ↔ ∃ t ∈ valid P K,
      ∃ s : CriticalOrder.Switches P K c t, ∃ᶠ z in 𝓝[>] t, s.Beats J z := by
  rw [h.formulas,h.validity]
  exact Ray.obstruction hp hk h.1 hc

theorem final_law (hp : 1 ≤ P) (hk : 1 ≤ K) (he : Recovery.Estimate P K) :
    ∃ f : Law, (∀ z : ℝ, 0 < z → 0 < Polynomial.aeval z f.den) ∧
      ∀ᶠ z : ℝ in atTop, IsGLB (values P K z) (f.value z) := by
  obtain ⟨J,hj,hJ⟩ := final hp hk he
  obtain ⟨f,_,_,hd,hf⟩ := Ray.eventual_law hp hk hj
  refine ⟨f,hd,?_⟩
  filter_upwards [hJ,hf] with z hh hl
  exact hh.glb.mp hl

theorem final_winners (hp : 1 ≤ P) (hk : 1 ≤ K) (he : Recovery.Estimate P K) :
    ∃ S : Set Center, S.Finite ∧
      ∀ᶠ z : ℝ in atTop, ∀ c, optimizer P K c z ↔ c ∈ S := by
  obtain ⟨J,hj,hJ⟩ := final hp hk he
  obtain ⟨S,hs,hh⟩ := Ray.eventual_winners hp hk hj
  refine ⟨S,hs,?_⟩
  filter_upwards [hJ,hh] with z h hz c
  exact (h.best c).trans (hz c)

end Patterns.Weighted.Cover
