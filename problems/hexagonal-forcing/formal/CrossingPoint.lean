import FifthFactor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The only positive root is in a short rational interval.
No numerical root finder enters this proof. -/
namespace Hex.Honey.Charge
variable {x y : ℝ}

theorem quintic_lt (h : 0≤x) (e : x<y) : quintic x<quintic y := by
  unfold quintic
  have p : 0≤y := h.trans e.le
  gcongr

theorem quintic_root : ∃! x : ℝ, 0<x ∧ quintic x=0 := by
  have c : Continuous (quintic : ℝ → ℝ) := by
    unfold quintic
    fun_prop
  have p : quintic (0:ℝ)<0 := by norm_num [quintic]
  have q : 0<quintic (1:ℝ) := by norm_num [quintic]
  obtain ⟨x,h,g⟩ := intermediate_value_Icc (zero_le_one' ℝ) c.continuousOn ⟨p.le,q.le⟩
  have z : 0<x := h.1.lt_of_ne (fun e => p.ne (e.symm ▸ g))
  refine ⟨x,⟨z,g⟩,?_⟩
  rintro y ⟨u,f⟩
  rcases lt_trichotomy y x with a|a|a
  · exact ((quintic_lt u.le a).ne (f.trans g.symm)).elim
  · exact a
  exact ((quintic_lt z.le a).ne (g.trans f.symm)).elim

noncomputable def cross : ℝ := quintic_root.choose

theorem cross_ok : 0<cross ∧ quintic cross=0 := quintic_root.choose_spec.1

theorem cross_band :
    (300532219847:ℝ)/1000000000000<cross ∧ cross<(300532219848:ℝ)/1000000000000 := by
  constructor
  · by_contra! h
    have b : quintic ((300532219847:ℝ)/1000000000000)<0 := by norm_num [quintic]
    rcases h.eq_or_lt with e|e
    · rw [← e,cross_ok.2] at b
      exact lt_irrefl _ b
    exact (quintic_lt cross_ok.1.le e).not_ge (b.le.trans cross_ok.2.ge)
  by_contra! h
  have b : 0<quintic ((300532219848:ℝ)/1000000000000) := by norm_num [quintic]
  rcases h.eq_or_lt with e|e
  · rw [e,cross_ok.2] at b
    exact lt_irrefl _ b
  exact (quintic_lt (by norm_num) e).not_ge (cross_ok.2.le.trans b.le)

theorem cross_lt_one : cross<1 := cross_band.2.trans (by norm_num)

theorem root_iff (h : 0<x) : quintic x=0 ↔ x=cross :=
  ⟨fun e => quintic_root.unique ⟨h,e⟩ cross_ok,fun e => e.symm ▸ cross_ok.2⟩

end Hex.Honey.Charge
