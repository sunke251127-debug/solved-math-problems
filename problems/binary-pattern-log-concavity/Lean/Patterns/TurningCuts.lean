import Patterns.TurningPatch
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Crossing weights at consecutive positive integers

A root track gives the single crossing for every sufficiently large
integer n on a common right interval. Its finitely many unused values
are arbitrary. The strict sign statements apply at every weight in
the closed comparison interval.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Set Filter Topology

def invN (n : ℕ) : ℝ := 1/n

theorem invN_pos {n : ℕ} (hn : 0 < n) : 0 < invN n := by unfold invN; positivity

theorem invN_tendsto : Tendsto invN atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem invN_next {n : ℕ} (hn : 0 < n) : nextInv (invN n) = invN (n+1) := by
  rw [nextInv,invN,invN,Nat.cast_add,Nat.cast_one]
  field_simp

theorem invN_anti {n m : ℕ} (hn : 0 < n) (h : n < m) : invN m < invN n :=
  one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h)

variable {t d a b : ℝ} {F : Point → ℝ} {w : ℕ → ℝ} {n m : ℕ} {z : ℝ}

structure RootAt (t d : ℝ) (F : Point → ℝ) (n : ℕ) (z : ℝ) : Prop where
  pos : 0 < n
  small : invN n ∈ Ioc 0 d
  inside : z ∈ Ioo t (t+d)
  zero : F (z,invN n) = 0

structure Track (t d : ℝ) (F : Point → ℝ) (w : ℕ → ℝ) : Prop where
  patch : Patch t d F
  roots : ∀ᶠ n in atTop, RootAt t d F n (w n)

theorem Patch.track (h : Patch t d F) : ∃ w, Track t d F w := by
  have hh : ∀ᶠ n in atTop, ∃ z, RootAt t d F n z := by
    have he := h.right_negative (show t+d ∈ Ioc t (t+d) from ⟨lt_add_of_pos_right _ h.pos,le_rfl⟩)
    filter_upwards [eventually_gt_atTop 0, invN_tendsto.eventually_lt_const h.pos,
      invN_tendsto.eventually he] with n hn hu hn'
    have hi : invN n ∈ Ioc 0 d := ⟨invN_pos hn,hu.le⟩
    obtain ⟨z,hz,hz'⟩ := h.root_exists hi hn'
    exact ⟨z,hn,hi,hz,hz'⟩
  classical
  let w (n : ℕ) := if e : ∃ z, RootAt t d F n z then e.choose else t
  refine ⟨w,h,hh.mono ?_⟩
  intro n hn
  rw [show w n = hn.choose from dif_pos hn]
  exact hn.choose_spec

theorem Crossing.track (h : Crossing t a b F) : ∃ d w, Track t d F w := by
  obtain ⟨d,hd⟩ := h.patch
  exact ⟨d,hd.track⟩

namespace RootAt

theorem domain (h : RootAt t d F n z) : z ∈ Icc t (t+d) :=
  Ioo_subset_Icc_self h.inside

theorem sign (h : RootAt t d F n z) (hp : Patch t d F) {y : ℝ} (hy : y ∈ Icc t (t+d)) :
    (F (y,invN n) < 0 ↔ z < y) ∧ (F (y,invN n) = 0 ↔ y = z) ∧
    (0 < F (y,invN n) ↔ y < z) := by
  have ha := hp.down _ (Ioc_subset_Icc_self h.small)
  rcases lt_trichotomy y z with h₁|rfl|h₁
  · have h₂ : 0 < F (y,invN n) := h.zero.symm.trans_lt (ha hy h.domain h₁)
    simp only [h₂,h₂.not_gt,h₂.ne',h₁,h₁.not_gt,h₁.ne,iff_self,and_self]
  · simp [h.zero]
  · have h₂ : F (y,invN n) < 0 := (ha h.domain hy h₁).trans_eq h.zero
    simp only [h₂,h₂.not_gt,h₂.ne,h₁,h₁.not_gt,h₁.ne',iff_self,and_self]

theorem anti (h : RootAt t d F n z) (hp : Patch t d F) {y : ℝ}
    (hm : RootAt t d F m y) (hn : n < m) : y < z := by
  apply (hm.sign hp h.domain).1.mp
  exact (hp.up _ h.domain (Ioc_subset_Icc_self hm.small) (Ioc_subset_Icc_self h.small)
    (invN_anti h.pos hn)).trans_eq h.zero

end RootAt

theorem Track.anti (h : Track t d F w) : ∀ᶠ n in atTop, w (n+1) < w n := by
  filter_upwards [h.roots,(tendsto_add_atTop_nat 1).eventually h.roots] with n hn hm
  exact hn.anti h.patch hm (Nat.lt_succ_self _)

theorem Track.tendsto (h : Track t d F w) : Tendsto w atTop (𝓝 t) := by
  refine tendsto_order.2 ⟨fun u hu => h.roots.mono (fun n hn => hu.trans hn.inside.1),?_⟩
  intro u hu
  have hm : min u (t+d) ∈ Ioc t (t+d) :=
    ⟨lt_min hu (lt_add_of_pos_right _ h.patch.pos),min_le_right _ _⟩
  filter_upwards [h.roots,invN_tendsto.eventually (h.patch.right_negative hm)] with n hn hs
  exact ((hn.sign h.patch (Ioc_subset_Icc_self hm)).1.mp hs).trans_le (min_le_left _ _)

end Patterns.Weighted.Turning
