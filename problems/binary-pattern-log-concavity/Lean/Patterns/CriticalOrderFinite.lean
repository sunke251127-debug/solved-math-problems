import Patterns.CriticalOrderAttained
import Patterns.LongPatternMinimum

/-!
# Finite rational formulas off the moving boundary

Inside the first-order cap use a common finite table on a compact
interval. At a failing positive weight a single strict witness defeats
the tails near that weight. Both arguments work on either side.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Low LongPattern Filter Topology Set

def OnFilter (V : ℝ → Set ℝ) (l : Filter ℝ) : Prop :=
  ∃ S : Set Branch, S.Finite ∧ ∀ᶠ z in l, ∃ f ∈ S,
    f.den.eval z ≠ 0 ∧ IsGLB (V z) (f.value z)

def referenceBranch (f : Law) : Branch :=
  ⟨f.num.map (algebraMap ℚ ℝ),f.den.map (algebraMap ℚ ℝ)⟩

def references (P K : ℕ) : Set Branch :=
  {referenceBranch (flatLaw K),referenceBranch (oddLaw P (firstOddAtLeast K))}

variable {P K J : ℕ} {t z : ℝ} {l : Filter ℝ}

theorem references_finite (P K : ℕ) : (references P K).Finite :=
  (finite_singleton _).insert _

theorem reference_choice (P K : ℕ) (hz : 0 ≤ z) :
    ∃ f ∈ references P K, f.den.eval z ≠ 0 ∧ f.value z = reference P K z := by
  let j := firstOddAtLeast K
  rcases le_total (scale 1 K) (oddGap j (z/(P:ℝ)^2)) with hl|hl
  · refine ⟨_,mem_insert _ _,?_⟩
    simp only [referenceBranch,Branch.value,Polynomial.eval_map]
    exact ⟨(flat_den K z).ne',(flat_value K z).trans (min_eq_left hl).symm⟩
  refine ⟨_,mem_insert_of_mem _ (mem_singleton _),?_⟩
  simp only [referenceBranch,Branch.value,Polynomial.eval_map]
  exact ⟨(odd_den P j hz).ne',(odd_value P j hz).trans (min_eq_right hl).symm⟩

theorem finite_on_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    {U : ℝ} (he : ∀ᶠ z in l, z ∈ cap P K ∧ z ≤ U) :
    OnFilter (scores P K J) l := by
  obtain ⟨N,hN⟩ := compact_minimum hp hk hj (isCompact_Icc (a:=0) (b:=U))
  refine ⟨_,(references_finite P K).union ((list_finite P K J N).image branch),?_⟩
  filter_upwards [he] with z hz
  obtain ⟨y,hy,hv⟩ := hN z ⟨hz.1.1,hz.2⟩ hz.1
  rcases hv.1 with rfl|⟨c,⟨hc,hs⟩,rfl⟩
  · obtain ⟨f,hf,hd,hh⟩ := reference_choice P K hz.1.1
    exact ⟨f,.inl hf,hd,hh.symm ▸ hy⟩
  obtain ⟨hd,hh⟩ := branch_spec c hs
  exact ⟨_,.inr (mem_image_of_mem _ hc),hd.ne',hh.symm ▸ hy⟩

theorem finite_on_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∉ LongPattern.window P K J) :
    ∃ N, ∀ᶠ z in 𝓝 t, ∃ d ∈ list P K J N, bandBest P K J d z := by
  obtain ⟨d,hd,hs,_,hg⟩ := IntegerSearch.strictly_below hp hk hj ht.le le_rfl hv
  obtain ⟨hf,hi,_⟩ := IntegerSearch.in_scope hd
  obtain ⟨N,hN⟩ := longer_lose hp hk ht d hs hg (LastShift.column_count P K J (bound J (t+1))).1
    (fun _ hc => hc.1)
  refine ⟨N,?_⟩
  filter_upwards [hN,Ioo_mem_nhds ht (lt_add_of_pos_right t one_pos)] with z hz hu
  have hx : z ∉ LongPattern.window P K J := fun h =>
    hz.2.1.not_ge (h.2.1 ⟨d,hf,hi,hz.1,rfl⟩)
  obtain ⟨e,he,hs',hl,hg'⟩ := IntegerSearch.strictly_below hp hk hj hu.1.le le_rfl hx
  obtain ⟨hf',hi',_⟩ := IntegerSearch.in_scope he
  have hb := below hp hk hu.1.le hu.2.le hf' hi' hs' hg'.le
  have hn : e.n ≤ N := by
    by_contra! hgt
    have hh := hz.2.2 e.n hgt.le (resize e 1 le_rfl) ⟨hf',hi',hb,rfl⟩
    exact hh.2.not_ge (hl.2 ⟨d,hf,hi,hz.1,rfl⟩)
  exact ⟨e,⟨bounded_test _ hp hk hf' hn hs' hg'.le,hi'⟩,hi',hf',hs',hl⟩

theorem failing_formulas (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∉ LongPattern.window P K J) (hl : l ≤ 𝓝 t) :
    OnFilter (scores P K J) l := by
  obtain ⟨N,hN⟩ := finite_on_failure hp hk hj ht hv
  refine ⟨_,(list_finite P K J N).image branch,?_⟩
  filter_upwards [hN.filter_mono hl] with z hz
  obtain ⟨d,hd,_,_,hs,ho⟩ := hz
  obtain ⟨he,hg⟩ := branch_spec d hs
  exact ⟨_,mem_image_of_mem _ hd,he.ne',hg.symm ▸ ho.isGLB⟩

end Patterns.Weighted.CriticalOrder
