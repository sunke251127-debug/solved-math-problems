import Patterns.AxisBandPivot

/-!
# Local tests left by a third component

The central test concerns a genuinely valid weight. The other
tests require a length minimum, and can use different word
lengths at the two ends of an interval of failure.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Filter

variable {P K J : ℕ} {b d : ℝ}

def Short (P K J : ℕ) (d : ℝ) : Prop :=
  ∃ z ≤ d, ∃ c : Center, c.p < 55 ∧ Edge P K J .left z c

def Slow (P K J : ℕ) (b : ℝ) : Prop :=
  ∃ z ≤ b, ∃ c : Center, 55 ≤ c.p ∧ Edge P K J .left z c ∧
    z ≤ 2000*(P:ℝ)^2 ∧ drop P (firstOddAtLeast K) z < 3/100 ∧ fall c.gap z < 3/100

def Fast (P K J : ℕ) (b d : ℝ) : Prop :=
  ∃ v w : ℝ, ∃ c : Center, ∃ n : ℕ, ∃ hn : 1 ≤ n,
    b ≤ v ∧ v < w ∧ w ≤ d ∧ 55 ≤ c.p ∧ Edge P K J .left w c ∧
    Hole P K v w c ∧ Point P K .right v (resize c n hn) ∧
    1/4 < drop P (firstOddAtLeast K) v ∧ 1/4 < fall (resize c n hn).gap v

def Middle (P K : ℕ) (b : ℝ) : Prop :=
  (3/100 ≤ drop P (firstOddAtLeast K) b ∨ 2000*(P:ℝ)^2 < b) ∧
  drop P (firstOddAtLeast K) b ≤ 1/4

theorem Pair.tests (h : Pair P K J b d) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    1 < b ∧ b < d ∧ (Short P K J d ∨ Slow P K J b ∨ Fast P K J b d ∨ Middle P K b) := by
  obtain ⟨_,u,v,w,i,l,hu,hv,hw,hi,hl,_,hh⟩ := h
  have hb := (hi.arithmetic hp hk).2.trans_le hu
  have hbd := (hv.trans_lt hh.1).trans_le hw
  refine ⟨hb,hbd,?_⟩
  rcases lt_or_ge i.p 55 with hsi|hsi
  · exact .inl ⟨u,hu.trans hbd.le,i,hsi,hi⟩
  rcases lt_or_ge l.p 55 with hsl|hsl
  · exact .inl ⟨w,hw,l,hsl,hl⟩
  right
  have hu' := zero_lt_one.trans (hi.arithmetic hp hk).2
  have hb' := zero_lt_one.trans hb
  rcases lt_or_ge (1/4) (drop P (firstOddAtLeast K) b) with hf|hf
  · obtain ⟨n,hn,hm⟩ := hh.2.2.2
    exact .inr (.inl ⟨v,w,l,n,hn,hv,hh.1,hw,hsl,hl,hh,hm,
      hf.trans_le (drop_mono hp hb' hv _),
      hf.trans_le ((hm.after hp hk hb' hv).2 (active hp hb' hf.le).le)⟩)
  rcases le_or_gt (3/100) (drop P (firstOddAtLeast K) b) with he|he
  · exact .inr (.inr ⟨.inl he,hf⟩)
  rcases lt_or_ge (2000*(P:ℝ)^2) b with ht|ht
  · exact .inr (.inr ⟨.inr ht,hf⟩)
  exact .inl ⟨u,hu,i,hsi,hi,hu.trans ht,(drop_mono hp hu' hu _).trans_lt he,
    (hi.before hp hk hu).1.trans_lt he⟩

theorem obstruction (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ d ∈ valid P K, 1 < b ∧ b < d ∧
      (Middle P K b ∨ ∀ᶠ J in atTop, Short P K J d ∨ Slow P K J b ∨ Fast P K J b d) := by
  obtain ⟨b,hb,d,hd,he⟩ := (pairs hp hk).mp h
  obtain ⟨_,hx⟩ := he.exists
  obtain ⟨hb',hbd,_⟩ := hx.tests hp hk
  refine ⟨b,hb,d,hd,hb',hbd,?_⟩
  by_cases hm : Middle P K b
  · exact Or.inl hm
  right
  filter_upwards [he] with J hj
  rcases (hj.tests hp hk).2.2 with hs|hs|hs|hs
  · exact .inl hs
  · exact .inr (.inl hs)
  · exact .inr (.inr hs)
  exact (hm hs).elim

end Patterns.Weighted.AxisBand
