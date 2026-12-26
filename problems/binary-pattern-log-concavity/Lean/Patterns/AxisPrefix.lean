import Patterns.AxisFamilies
import Patterns.AxisContact

/-!
# Building the closed initial segment in the residual case

The paper uses the constant tilt zero on the low-score rows and at
p = 2. For the other short extras the tilt is pH. Its only role here
is to specify which comparisons are temporarily relaxed.

The three hypotheses in `Contacts` are analytic inputs. The construction
allows infinitely many rows and does not require a common neighborhood.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter

def short (P K : ℕ) (c : Center) : Prop := c.fits P K ∧ c.p ≤ 24 ∧ c.three

/-- The unit interval already has a strict comparison. -/
def window (P K : ℕ) := cap P K ∩ Ici 1

structure Contacts (P K : ℕ) where
  tilt : Center → ℝ → ℝ
  continuous : ∀ c, short P K c → ∀ z ∈ window P K, ContinuousAt (tilt c) z
  edge : ∀ c, short P K c → ∀ z ∈ window P K, tilt c z = 6 → 0 < c.diff P K z
  drops : ∀ c, short P K c → ∀ z ∈ window P K, tilt c z < 6 → c.diff P K z = 0 →
    Drops (c.diff P K) z

variable {P K : ℕ} {z : ℝ}

namespace Contacts

variable (d : Contacts P K)

def test (c : Center) : Set ℝ := relaxed (d.tilt c) (c.diff P K)

/-- The initial segment before restoring the long and middle subfamilies. -/
def segment : Set ℝ :=
  {z | z ∈ cap P K ∧ ∀ c, short P K c → z ∈ d.test c}

theorem contains (hp : 2 ≤ P) (hk : 1 ≤ K) : valid P K ⊆ d.segment := by
  intro z hz
  have hp' : 1 ≤ P := by omega
  refine ⟨valid_subset_cap hp' hk hz,?_⟩
  intro c hc
  have hi := ((c.three_iff hz.1 (hp.trans hc.1.1)).mp hc.2.2).2.1
  exact .inr (sub_nonneg.mpr ((valid_iff hp' hk hz.1).mp hz c hc.1 hi))

theorem unit (hp : 2 ≤ P) (hk : 1 ≤ K) : Icc 0 1 ⊆ d.segment :=
  (unit_valid (by omega) hk).trans (d.contains hp hk)

private theorem test_closed (hp : 2 ≤ P) (hk : 1 ≤ K) {c : Center} (hc : short P K c) :
    IsClosed (window P K ∩ d.test c) := by
  have hw : IsClosed (window P K) := (cap_initial (by omega) hk).closed.inter isClosed_Ici
  refine relaxed_closed _ hw ?_ (fun z hz => (d.continuous c hc z hz).continuousWithinAt)
  exact fun _ hz => (c.diff_continuousAt hz.1.1 (hp.trans hc.1.1) hc.2.2).continuousWithinAt

theorem segment_closed (hp : 2 ≤ P) (hk : 1 ≤ K) : IsClosed d.segment := by
  have hi := cap_initial (P:=P) (by omega) hk
  refine isClosed_iff_frequently.mpr ?_
  intro z h
  have hz : z ∈ cap P K :=
    isClosed_iff_frequently.mp hi.closed z (h.mono fun _ hx => hx.1)
  rcases le_or_gt z 1 with h1|h1
  · exact d.unit hp hk ⟨hz.1,h1⟩
  refine ⟨hz,?_⟩
  intro c hc
  have hw : z ∈ window P K ∩ d.test c := by
    apply isClosed_iff_frequently.mp (d.test_closed hp hk hc)
    exact (h.and_eventually (lt_mem_nhds h1)).mono fun _ hx =>
      ⟨⟨hx.1.1,le_of_lt hx.2⟩,hx.1.2 c hc⟩
  exact hw.2

theorem segment_initial (hp : 2 ≤ P) (hk : 1 ≤ K) : Initial d.segment := by
  apply initial_of_down (d.segment_closed hp hk) (fun _ hx => hx.1.1)
    (d.unit hp hk ⟨zero_le_one,le_rfl⟩)
  intro a b ha hab hb
  rcases le_or_gt a 1 with ha'|ha'
  · exact d.unit hp hk ⟨ha,ha'⟩
  have hw : Icc a b ⊆ window P K := by
    intro x hx
    exact ⟨(cap_initial (by omega) hk).down (ha.trans hx.1) hx.2 hb.1,ha'.le.trans hx.1⟩
  have hw' : Ioc a b ⊆ window P K := Ioc_subset_Icc_self.trans hw
  refine ⟨(hw ⟨le_rfl,hab⟩).1,?_⟩
  intro c hc
  exact relaxed_down hab
    (fun _ hx => c.diff_continuousAt (hw hx).1.1 (hp.trans hc.1.1) hc.2.2)
    (fun x hx => d.continuous c hc x (hw hx))
    (fun x hx => d.edge c hc x (hw' hx))
    (fun x hx => d.drops c hc x (hw' hx)) (hb.2 c hc)

end Contacts
end Patterns.Weighted.Axis
