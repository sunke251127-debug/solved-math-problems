import Patterns.AxisFlowRemoteContact
import Patterns.AxisFlowEntryForbidden

/-!
# Isolating a short crossing above the uniform cutoff

The reduction retains the actual crossing, the
comparison at all lengths for its score and the
strict first-order condition at the original cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J j n i p : ℕ} {c : Center} {x y z w a b u v d s : ℝ}

theorem remote_exit (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (h : Point P K .right z c) (hv : b ∈ valid P K) (hb : 0 < b) (hz : b ≤ z) (ht : z ≤ 2*b)
    (hl : 756*((max P 55:ℕ):ℝ)^2 < b) (hs : 1/4 < drop P (firstOddAtLeast K) b)
    (ha : 0 < firstCoeff P (firstOddAtLeast K) z) :
    c.p < 55 ∧ remoteExit P K c z := by
  have hk' : 278 ≤ K := by omega
  have hf := back_test hp hk' h hv hb hz hl hs
  have hx : 10^32 < b/(P:ℝ)^2 :=
    lt_of_not_ge fun he => (remote_drop hp hk hb he).not_ge (by linarith only [hs])
  have hy := hx.trans_le (div_le_div_of_nonneg_right hz (sq_nonneg _))
  have hg := h.2.2.1.2.2.le.trans_lt (large_value hp hv hz ht (by linarith only [hy]))
  have hw : c.p < 55 := by
    by_contra! hw
    have hh : Tight P K z c :=
      ⟨point_bounds hp hk' hw h,.inr ⟨h,hf,hl.trans_le hz,fun _ => hg⟩⟩
    exact hh.impossible hp hk ha.le (.inr hf.2.1)
  have hu : P ≤ 330 := h.2.2.1.1.1.trans (by omega)
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hd : 10^32 ≤ b := by
    rw [lt_div_iff₀ (by positivity)] at hx
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp')).trans hx.le
  obtain ⟨x,hx,hu',he⟩ := remote_test_root hd
  have hs' := (Slope.antitone P K hb.le hz).trans
    (valid_profile hp hb hv hu (show x ∈ Ioo (0:ℝ) 1 from ⟨hx,by linarith only [hu']⟩))
  exact ⟨hw,h,hy,h.2.2.1.2.2.le.trans_lt (hs'.trans_lt (remote_compare hb hx hu' he)),hf.2.1⟩

theorem localized_witness (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p < 55 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ ((compactEntry P K c z ∧ z < 1187800) ∨ remoteExit P K c z) := by
  have hk' : 1 ≤ K := by omega
  have hh : High P K := ⟨by omega,.inr (le_trans (by omega : 45000 ≤ K)
    (Nat.le_mul_of_pos_left K hp))⟩
  obtain ⟨b,hb,hb',d,hd,he⟩ := near_exit hp hk' hn
  obtain ⟨J,⟨u,v,i,l,hu,hv,ht,hvd,hi,hl⟩,hj⟩ :=
    ((he (2*b) (by linarith)).and (eventually_ge_atTop (firstOddAtLeast K))).exists
  have hc := window_cap hp hk' hj (valid_subset hp hk' hj hd)
  have hpos : ∀ x : ℝ, 0 ≤ x → x < d → 0 < firstCoeff P (firstOddAtLeast K) x :=
    fun _ hx hxd => hc.2.trans_lt (coeff_strict hp (firstOddAtLeast_pos K hk') hx hc.1 hxd)
  rcases high_separation hp hh hb' hb with ⟨hu',hs⟩|⟨hu',hs⟩
  · have h := hi.point hp hk' hj
    have ha := hpos u h.1.1 ((hu.trans hv).trans_lt hvd)
    obtain ⟨hw,hf⟩ := compact_entry hp hk hj hi hu hb' hu' hs ha
    have hu₀ := entry_window hp (h.2.2.1.1.1.trans hw.le) hk hb hu'
    exact ⟨i,h.2.2.1.1,hw,u,(h.arithmetic hp hk').2,ha,.inl ⟨hf,hu.trans_lt hu₀⟩⟩
  have h := hl.point hp hk' hj
  have ha := hpos v h.1.1 hvd
  obtain ⟨hw,hf⟩ := remote_exit hp hk h hb hb' hv ht.le hu' hs ha
  exact ⟨l,h.2.2.1.1,hw,v,(h.arithmetic hp hk').2,ha,.inr hf⟩

theorem remote_witness (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p < 55 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ (compactEntry P K c z ∨ remoteExit P K c z) := by
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := localized_witness hp hk hn
  exact ⟨c,hs,hc,z,hz,ha,ht.imp_left And.left⟩

end Patterns.Weighted.AxisFlow
