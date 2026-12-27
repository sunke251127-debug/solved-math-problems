import Patterns.AxisPressureSeparate
import Patterns.AxisBandObstruction

/-!
# The two remaining local tests in the large parameter range

A hypothetical third component gives a slow return at all
large score ceilings or a fast departure at all large score
ceilings. The alternative is fixed by a single valid weight
between the two gaps in the validity set.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand Filter

variable {P K : ℕ} {b : ℝ}

theorem no_middle (hp : 55 ≤ P) (hk : 278 ≤ K)
    (hb : 0 < b) (hv : b ∈ valid P K) : ¬Middle P K b := by
  have hp' : 0 < P := by omega
  rintro ⟨hu,hd⟩
  rcases separate hp hk hb hv with ⟨h,h'⟩|⟨_,h⟩
  · rw [div_lt_iff₀ (by positivity)] at h
    exact hu.elim h'.not_ge fun hh => by linarith only [h,hh,sq_nonneg (P:ℝ)]
  exact h.not_ge hd

theorem remaining (hp : 55 ≤ P) (hk : 278 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ d ∈ valid P K, 1 < b ∧ b < d ∧
      ((b/(P:ℝ)^2 < 506 ∧ ∀ᶠ J in atTop, Slow P K J b) ∨
       (756 < b/(P:ℝ)^2 ∧ ∀ᶠ J in atTop, Fast P K J b d)) := by
  have hp' : 1 ≤ P := by omega
  have hk' : 1 ≤ K := by omega
  obtain ⟨b,hb,d,hd,he⟩ := (pairs hp' hk').mp h
  obtain ⟨_,hx⟩ := he.exists
  obtain ⟨hb',hbd,_⟩ := hx.tests hp' hk'
  have ht := zero_lt_one.trans hb'
  refine ⟨b,hb,d,hd,hb',hbd,?_⟩
  rcases separate hp hk ht hb with ⟨hl,hs⟩|⟨hl,hf⟩
  · refine .inl ⟨hl,?_⟩
    rw [div_lt_iff₀ (by positivity)] at hl
    filter_upwards [he] with J hj
    obtain ⟨_,u,_,_,i,_,hu,_,_,hi,_⟩ := hj
    have hi' := zero_lt_one.trans (hi.arithmetic hp' hk').2
    exact ⟨u,hu,i,hp.trans hi.best.2.1.1,hi,
      by linarith only [hu,hl,sq_nonneg (P:ℝ)],
      (drop_mono hp' hi' hu _).trans_lt hs,(hi.before hp' hk' hu).1.trans_lt hs⟩
  refine .inr ⟨hl,?_⟩
  filter_upwards [he] with J hj
  obtain ⟨_,_,v,w,_,l,_,hv,hw,_,hw',_,hh⟩ := hj
  obtain ⟨n,hn,hm⟩ := hh.2.2.2
  exact ⟨v,w,l,n,hn,hv,hh.1,hw,hp.trans hw'.best.2.1.1,hw',hh,hm,
    hf.trans_le (drop_mono hp' ht hv _),
    hf.trans_le ((hm.after hp' hk' ht hv).2 (active hp' ht hf.le).le)⟩

end Patterns.Weighted.AxisPressure
