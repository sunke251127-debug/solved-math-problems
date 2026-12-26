import Patterns.JointCover
import Mathlib.Analysis.Real.Cardinality

/-!
# Escaping lengths rule out a finite list of rational formulas

Coefficients here may be arbitrary real numbers. For each proposed
branch and literal center, coincidence at a regular point is either
a polynomial identity or one of finitely many exceptions. There are
only countably many centers. Thus the exceptions cannot cover any
open interval, even when different centers tie.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology Polynomial

structure Branch where
  num : ℝ[X]
  den : ℝ[X]

def Branch.value (f : Branch) (z : ℝ) := f.num.eval z / f.den.eval z

def branch (c : Center) : Branch :=
  ⟨(centerLaw c).num.map (algebraMap ℚ ℝ),(centerLaw c).den.map (algebraMap ℚ ℝ)⟩

theorem branch_spec (c : Center) {z : ℝ} (hi : 0 < c.row z c.k) :
    0 < (branch c).den.eval z ∧ (branch c).value z = c.gap z := by
  simp only [Branch.value,branch,eval_map]
  exact ⟨center_den c hi,center_value c hi⟩

def FiniteFormulas (P K : ℕ) (t : ℝ) : Prop :=
  ∃ S : Set Branch, S.Finite ∧ ∀ᶠ z in 𝓝[>] t, ∃ f ∈ S,
    f.den.eval z ≠ 0 ∧ IsGLB (values P K z) (f.value z)

variable {P K : ℕ} {t z : ℝ}

theorem fixedMinimum.finite (h : fixedMinimum P K t) : FiniteFormulas P K t := by
  obtain ⟨c,hc⟩ := h
  refine ⟨{branch c},finite_singleton _,?_⟩
  filter_upwards [hc] with z hz
  obtain ⟨hd,he⟩ := branch_spec c hz.2.1
  exact ⟨branch c,rfl,hd.ne',he.symm ▸ hz.2.2.isGLB⟩

private theorem centers_countable : Countable Center := by
  let code (c : Center) := (c.base,c.start,c.a,c.b,c.n,c.k)
  have hi : Function.Injective code := by
    intro c d he
    cases c
    cases d
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl
  exact hi.countable

private def cross (c : Center) (f : Branch) : ℝ[X] :=
  (branch c).num * f.den - f.num * (branch c).den

private theorem cross_iff {c : Center} {f : Branch} (hi : 0 < c.row z c.k)
    (hd : f.den.eval z ≠ 0) : (cross c f).eval z = 0 ↔ c.gap z = f.value z := by
  obtain ⟨hb,he⟩ := branch_spec c hi
  rw [← he,Branch.value,Branch.value,div_eq_div_iff hb.ne' hd,cross,eval_sub,
    eval_mul,eval_mul,sub_eq_zero]

private theorem avoid (S : Set Branch) (hs : S.Finite) (t : ℝ) :
    ∃ᶠ z in 𝓝[>] t, ∀ f ∈ S, ∀ c : Center, (cross c f).eval z = 0 → cross c f = 0 := by
  letI := centers_countable
  let E := ⋃ f ∈ S, ⋃ c : Center, (cross c f).rootSet ℝ
  have hc : E.Countable := hs.countable.biUnion fun f _ =>
    countable_iUnion fun c => ((cross c f).rootSet_finite ℝ).countable
  by_contra h
  have he : E ∈ 𝓝[>] t := by
    filter_upwards [not_frequently.mp h] with z hz
    push Not at hz
    obtain ⟨f,hf,c,hz,hn⟩ := hz
    refine mem_biUnion hf (mem_iUnion.mpr ⟨c,(mem_rootSet_of_ne hn).mpr ?_⟩)
    exact hz
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact (show t < u from hu).not_ge (Cardinal.Real.Ioo_countable_iff.mp (hc.mono hsub))

theorem escapes.no_finite (h : escapes P K t) (ht : 0 ≤ t)
    (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, optimizer P K c z) : ¬FiniteFormulas P K t := by
  rintro ⟨S,hs,he⟩
  have hall := ((avoid S hs t).and_eventually (he.and (ha.and self_mem_nhdsWithin)))
  let good := fun (f : Branch) (z : ℝ) => t < z ∧ f.den.eval z ≠ 0 ∧
    IsGLB (values P K z) (f.value z) ∧ (∃ c, optimizer P K c z) ∧
    ∀ c : Center, (cross c f).eval z = 0 → cross c f = 0
  have hh : ∃ᶠ z in 𝓝[>] t, ∃ f ∈ S, good f z := by
    refine hall.mono ?_
    rintro z ⟨hv,⟨f,hf,hd,hg⟩,hc,hz⟩
    exact ⟨f,hf,hz,hd,hg,hc,hv f hf⟩
  obtain ⟨f,_,hf⟩ := (frequently_exists_finite hs).mp hh
  obtain ⟨y,hy,hd,hg,⟨c,hc⟩,he⟩ := hf.exists
  have hi := hc.2.2.isGLB.unique hg
  have hp := he c ((cross_iff hc.2.1 hd).mpr hi)
  obtain ⟨z,⟨hz,hd',hg',_⟩,hn⟩ := (hf.and_eventually (h.optimizers c.n)).exists
  have hc' := (c.row_transfer c.k (ht.trans hy.le) (ht.trans_lt hz)).2 hc.2.1
  have hx : c.gap z = f.value z := (cross_iff hc' hd').mp (by rw [hp,eval_zero])
  have hs' : IsLeast (values P K z) (c.gap z) :=
    ⟨⟨c,hc.1,hc',rfl⟩,hx.symm ▸ hg'.1⟩
  exact lt_irrefl _ (hn c hc.1 hc' hs')

/-- For a given finite collection of formulas, choose one representative
of each identity with an eligible center. Arbitrarily close on the right
of every nonnegative weight, these representatives account for all exact
matches. The exceptional weights can be countably infinite. -/
theorem finite_selection (A : Center → Prop) {S : Set Branch} (hs : S.Finite) :
    ∃ s : Set Center, s.Finite ∧ ∀ y : ℝ, 0 ≤ y → ∃ᶠ z in 𝓝[>] y,
      ∀ f ∈ S, f.den.eval z ≠ 0 → ∀ c : Center, A c → 0 < c.row z c.k →
        c.gap z = f.value z → ∃ d ∈ s, A d ∧ 0 < d.row z d.k ∧ d.gap z = c.gap z := by
  classical
  let R (f : Branch) (c : Center) := A c ∧ 0 < c.row 1 c.k ∧ cross c f = 0
  let T := {f ∈ S | ∃ c, R f c}
  have hT : T.Finite := hs.subset fun _ hf => hf.1
  letI : Fintype T := hT.fintype
  have h : ∀ f : T, ∃ c, R f c := fun f => f.property.2
  choose a ha using h
  refine ⟨range a,finite_range _,fun y hy => ?_⟩
  refine ((avoid S hs y).and_eventually self_mem_nhdsWithin).mono ?_
  rintro z ⟨hz,hz'⟩ f hf hd c hc hi he
  have hp : 0 < z := hy.trans_lt hz'
  have hm : f ∈ T := ⟨hf,c,hc,(c.row_transfer _ hp.le one_pos).2 hi,
    hz f hf c ((cross_iff hi hd).mpr he)⟩
  let j : T := ⟨f,hm⟩
  have hi' := ((a j).row_transfer _ zero_le_one hp).2 (ha j).2.1
  refine ⟨a j,mem_range_self _,(ha j).1,hi',?_⟩
  have hx : cross (a j) f = 0 := (ha j).2.2
  exact ((cross_iff hi' hd).mp (by rw [hx,eval_zero])).trans he.symm

end Patterns.Weighted.Joint
