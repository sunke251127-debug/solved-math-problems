import Patterns.AxisFlowHighSlot

/-!
# Parameters for an odd row at high weight

Collect exactly the hypotheses used by the
common-order comparison and the restoration
of the two neighboring orders.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

structure HighRow (m : Model Z) (p n r s : ℕ) : Prop extends HighRange p n r s where
  width_eq : m.p=(p:ℝ)
  edge : m.boundary ≤ 1
  edge_order : m.boundary=0 ∨ s ≤ r
  odd : r%2=1
  weight : 10^32 ≤ m.z/(p:ℝ)^2
  limit : (r:ℝ)^2 ≤ 20000*(m.z/(p:ℝ)^2)
  coeff : 0 ≤ firstCoeff p r m.z
  mean : monomers (bare m) r ≤ 133/100*(p:ℝ)

theorem FarCandidate.high_row (h : FarCandidate P K c z x b) :
    HighRow (c.atWeight z h.data.weight.le).model c.p (usable c) (slotsAt c) (orderAt c) := by
  have hl := h.must_be_long
  obtain ⟨hw,ho,_,_,_,hc,_⟩ := h.long hl
  subst P
  obtain ⟨hr,hs,hv⟩ := slot_range c
  obtain ⟨hb,hd⟩ := boundary_range c h.data.weight.le
  have he : HighRange c.p (usable c) (slotsAt c) (orderAt c) :=
    ⟨h.width,h.data.large.trans hr,h.data.large.trans hs,by omega,by omega,hl⟩
  have hp := center_width c h.data.weight.le
  exact ⟨he,hp,hb,hd.symm.imp_right (fun ht => by omega),ho,h.region.2.2.1.le,
    h.slots_square,hc.le,h.mean_single _ hp rfl⟩

def highBase (m : Model Z) (r : ℕ) := baseline m (r-1)+baseline m r+1

theorem HighRow.baselines (h : HighRow m p n r s) :
    (p:ℝ) ≤ highBase m r ∧ highBase m r ≤ (p:ℝ)+2 := by
  obtain ⟨hl,hu⟩ := baseline_band m h.edge (r-1)
  obtain ⟨hl',hu'⟩ := baseline_band m h.edge r
  unfold highBase
  constructor <;> linarith only [hl,hu,hl',hu',h.width_eq]

theorem HighRow.budget_base (h : HighRow m p n r s) :
    (s:ℝ)*premium (bare m) r ≤ highBase m r := by
  have hr := h.slots
  obtain ⟨i,rfl⟩ : ∃ i, r=i+2 := ⟨r-2,by omega⟩
  have hw : 4 ≤ m.p := by rw [h.width_eq]; exact_mod_cast h.hp
  have hx : 700 ≤ m.z/m.p^2 := by rw [h.width_eq]; linarith only [h.weight]
  exact all_budget m h.width_eq hw h.edge h.odd hx h.coeff h.upper h.edge_order

end Patterns.Weighted.AxisFlow
