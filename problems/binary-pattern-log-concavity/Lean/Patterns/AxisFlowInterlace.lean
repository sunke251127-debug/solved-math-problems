import Patterns.AxisFlowBranches

/-!
# A uniform variance bound for variable weights

Both estimates are obtained from the row recurrence,
without a probabilistic representation or a limiting argument.
All nonnegative marking and boundary parameters are allowed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem interlace (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R) (n : ℕ) :
    Core m p R n i ∧ Extension m p R n i := by
  induction i with
  | zero =>
    have hc := core_zero m (by omega : 1 ≤ p) hr n
    refine ⟨hc,?_⟩
    intro a s ha hs
    rw [tier_one]
    exact (hc.ordinary hp hr hi ha hs).merge ((hc.band hp hr hi ha hs
      (Nat.zero_le p)).times m.hb)
  | succ i ih =>
    obtain ⟨hc,he⟩ := ih (by omega)
    have hf := hc.next he (by omega) hr
    refine ⟨hf,?_⟩
    intro a s ha hs
    rw [tier_two]
    exact (hf.ordinary hp hr hi ha hs).merge ((hf.pair hc he hp hr hi ha hs).times m.hz)

theorem variance_bound (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i a) (hs : s ≤ R) :
    0 ≤ spread (tier m p n i a) s ∧
    spread (tier m p n i a) s ≤ (i:ℝ)*p^2/4 :=
  ((interlace m hp hr hi n).1 ha hs).2

theorem offset_bounds (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i (a+d)) (hs : s ≤ R) :
    11/12*d ≤ freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ∧
    freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ≤ d :=
  (interlace m hp hr hi n).1.translate hp hr hi ha hs

end Patterns.Weighted.AxisFlow
