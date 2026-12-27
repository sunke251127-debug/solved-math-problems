import Patterns.FixedRateApproximation
import Patterns.FixedRateSharp

/-!
# The exact supremum for centers of full degree

The curve is optimized over r>1. Rounding the slack works
after every score cutoff. At each individual full center
the bound remains strict.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Filter Topology Set

variable {r u : ℝ} {P p K : ℕ} {c : Center}

def curve (P : ℕ) : Set ℝ := {u | ∃ r : ℝ, 1 < r ∧ u = shape P r}

def cap (P : ℕ) := sSup (curve P)

def longValues (P K : ℕ) : Set ℝ :=
  {u | ∃ c : Center, c.fits P K ∧ 0 < c.row 0 c.k ∧ Ratio.needed c ≤ c.n ∧
    u=normalized c}

theorem cap_lub (hp : 2 ≤ P) : IsLUB (curve P) (cap P) := by
  have hn : (curve P).Nonempty := ⟨_,2,by norm_num,rfl⟩
  have hb : BddAbove (curve P) := by
    refine ⟨4/((P:ℝ)-1)^2,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (shape_lt hr hp).le
  exact ⟨fun _ hx => le_csSup hb hx,fun _ hu => csSup_le hn hu⟩

theorem shape_le (hp : 2 ≤ P) (hr : 1 < r) : shape P r ≤ cap P :=
  (cap_lub hp).1 ⟨r,hr,rfl⟩

theorem shape_mono (hp : 1 ≤ P) (hr : 1 < r) (h : P ≤ p) : shape p r ≤ shape P r := by
  induction p,h using Nat.le_induction with
  | base => exact le_rfl
  | succ p h ih => exact (shape_decreases hr (hp.trans h)).le.trans ih

theorem full_lt (hp : 2 ≤ P) (hc : P ≤ c.p) (hn : Ratio.needed c ≤ c.n) :
    normalized c < cap P := by
  obtain ⟨r,hr,he⟩ := full_shape (hp.trans hc) hn
  exact he.trans_le ((shape_mono (by omega) hr hc).trans (shape_le hp hr))

theorem long_lub (hp : 2 ≤ P) (K : ℕ) : IsLUB (longValues P K) (cap P) := by
  constructor
  · rintro _ ⟨c,h,_,hn,rfl⟩
    exact (full_lt hp h.1 hn).le
  intro u hu
  apply (cap_lub hp).2
  rintro _ ⟨r,hr,rfl⟩
  apply le_of_tendsto (trial_limit hr (by omega : 1 ≤ P))
  filter_upwards [eventually_ge_atTop K] with m hm
  obtain ⟨c,ha,hb,_,_,hk,hn,hs,h⟩ := trial_word hp (show 0+P=P by omega)
    m (slack (1/(r-1)) (2*m+3))
  apply hu
  exact ⟨c,⟨by simp [Center.p,ha,hb],by omega⟩,hs,hn,h.symm⟩

theorem long_omitted (hp : 2 ≤ P) (K : ℕ) : cap P ∉ longValues P K := by
  rintro ⟨c,h,_,hn,he⟩
  exact (full_lt hp h.1 hn).ne' he

theorem cap_lower (hp : 2 ≤ P) (hu : u ∈ upperBounds (values P K)) : cap P ≤ u := by
  apply (long_lub hp K).2
  rintro _ ⟨c,h,hs,_,rfl⟩
  exact hu ⟨c,h,hs,rfl⟩

end Patterns.Weighted.FixedRate
