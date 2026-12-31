import PlaneBound
import Mathlib.Data.Fintype.EquivFin

/-! Encode each two-element set by the two variable coefficients of
its monic quadratic. This needs no generic-position assumption. -/
namespace Screening.Plane
open Finset
variable {β : Type} [DecidableEq β] {E : Finset (Finset β)} {T : Finset β}

noncomputable def label (β : Type) [Fintype β] (u : β) : ℚ :=
  ((Fintype.equivFin β u).val : ℚ)

theorem label_inj (β : Type) [Fintype β] : Function.Injective (label β) := by
  intro u v h
  apply (Fintype.equivFin β).injective
  apply Fin.ext
  unfold label at h
  exact_mod_cast h

noncomputable def first (c : β → ℚ) (e : Finset β) : ℚ := ∏ x ∈ e, c x
noncomputable def second (c : β → ℚ) (e : Finset β) : ℚ := -(∑ x ∈ e, c x)

theorem root {e : Finset β} {c : β → ℚ} (inj : Function.Injective c)
    (two : e.card = 2) (u : β) :
    line (first c) (second c) (c u) e = 0 ↔ u ∈ e := by
  obtain ⟨v,w,n,rfl⟩ := Finset.card_eq_two.mp two
  have h : line (first c) (second c) (c u) {v,w} = (c u-c v)*(c u-c w) := by
    simp [line, first, second, n]
    ring
  simp only [h,mul_eq_zero,sub_eq_zero,inj.eq_iff,mem_insert,mem_singleton]

def PairCover (E : Finset (Finset β)) (T : Finset β) :=
  ∀ e ∈ E, e.card = 2 ∧ ∃ u ∈ T, u ∈ e

def Test (E : Finset (Finset β)) (b : Finset β → ℕ) :=
  ∀ e ∈ E, ∃ S : Finset β, S.card ≤ b e ∧ Disjoint e S ∧
    ∀ f ∈ E, f≠e → ∃ u ∈ S, u ∈ f

theorem clip_pairs {c : β → ℚ} (inj : Function.Injective c)
    (h : PairCover E T) : Clipped (first c) (second c) E T.card := by
  apply truncate
  apply vanishes c
  intro e m
  obtain ⟨p,u,v,w⟩ := h e m
  exact ⟨u,v,(root inj p u).mpr w⟩

theorem sep_pairs {c : β → ℚ} (inj : Function.Injective c)
    {b : Finset β → ℕ} (h : PairCover E T) (a : Test E b) :
    Sep (first c) (second c) E b := by
  intro e m
  obtain ⟨S,sc,dis,hit⟩ := a e m
  refine ⟨_,(pool (first c) (second c) c S).widen
    (show S.card < b e ∨ (S.card = b e ∧ S.card+1 ≤ b e+1) by omega),?_,?_⟩
  · intro f fm n
    obtain ⟨u,v,w⟩ := hit f fm n
    exact prod_eq_zero v ((root inj (h f fm).1 u).mpr w)
  · unfold factors
    exact prod_ne_zero_iff.mpr fun u v y =>
      disjoint_left.mp dis ((root inj (h e m).1 u).mp y) v

/-- Weighted two-families inequality for pairs meeting a fixed transversal. -/
theorem weighted_pairs [Fintype β] {b : Finset β → ℕ} (ht : 0<T.card)
    (h : PairCover E T) (a : Test E b) :
    (∑ e ∈ E, (1 : ℚ) / (capacity T.card (b e) : ℚ)) ≤ 1 :=
  inverse_sum ht b (clip_pairs (label_inj β) h) (sep_pairs (label_inj β) h a)

theorem pack_pairs [Fintype β] {b w : Finset β → ℕ} {M : ℕ} (ht : 0<T.card)
    (h : PairCover E T) (a : Test E b)
    (mw : ∀ e ∈ E, w e * capacity T.card (b e) ≤ M) : (∑ e ∈ E, w e) ≤ M :=
  integral ht b w (clip_pairs (label_inj β) h) (sep_pairs (label_inj β) h a) mw

end Screening.Plane
