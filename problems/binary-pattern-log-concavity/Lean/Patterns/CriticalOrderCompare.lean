import Patterns.CriticalOrderCrossing

/-!
# Transferring signs to the scaled weight

For nonnegative s,u the comparison of the two powers is exactly
the comparison of their positive roots. All identities below are
for the original trial values at integer lengths.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology

def weight (t : ℝ) (e : ℕ) (s : ℝ) := t+s^e

def Match (x y : ℝ) : Prop :=
  (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y)

variable {t s u a b : ℝ} {e n : ℕ} {A B D E : Point → ℝ} {c : Center}

theorem match_sign (he : 0 < e) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ha : 0 < A (weight t e s,u)) (hb : 0 < B (weight t e s,u)) :
    Match (evalTest t e A B (weight t e s,u)) (scaled t e A B (s,u)) := by
  let x := u * radical e (B (weight t e s,u))
  let y := s * radical e (A (weight t e s,u))
  have hx : 0 ≤ x := mul_nonneg hu (radical_pos e hb).le
  have hy : 0 ≤ y := mul_nonneg hs (radical_pos e ha).le
  have hi : evalTest t e A B (weight t e s,u) = x^e-y^e := by
    unfold x y
    rw [mul_pow,mul_pow,radical_pow he hb.le,radical_pow he ha.le]
    simp [evalTest,weight]
  rw [hi]
  change Match (x^e-y^e) (x-y)
  simp only [Match,sub_neg,sub_eq_zero,sub_pos,pow_lt_pow_iff_left₀ hx hy he.ne',
    pow_left_inj₀ hx hy he.ne',pow_lt_pow_iff_left₀ hy hx he.ne',iff_self,and_self]

theorem Match.order {x y h r q : ℝ} (hu : 0 < u) (he : x-y = u*h)
    (hm : Match h q)
    (hs : (q < 0 ↔ r < s) ∧ (q = 0 ↔ s = r) ∧ (0 < q ↔ s < r)) :
    OrderAt x y s r :=
  order_of_factor hu he ⟨hm.1.trans hs.1,hm.2.1.trans hs.2.1,hm.2.2.trans hs.2.2⟩

structure Comparison (c : Center) (t : ℝ) (e : ℕ) (A B D E : Point → ℝ)
    (s : ℝ) (n : ℕ) : Prop where
  support : 0 < counts c (weight t e s) n c.k
  limit : trial c (weight t e s) n - (quotient c).val (weight t e s) 0 =
    invN n * evalTest t e A B (weight t e s,invN n)
  adjacent : trial c (weight t e s) n - trial c (weight t e s) (n+1) =
    (invN n-invN (n+1)) * evalTest t e D E (weight t e s,invN n)
  posA : 0 < A (weight t e s,invN n)
  posB : 0 < B (weight t e s,invN n)
  posD : 0 < D (weight t e s,invN n)
  posE : 0 < E (weight t e s,invN n)

theorem weight_limit (t : ℝ) (he : 0 < e) :
    Tendsto (weight t e) (𝓝 0) (𝓝 t) := by
  have hw : Continuous (weight t e) := continuous_const.add (continuous_id.pow e)
  simpa [weight,zero_pow he.ne'] using hw.tendsto 0

theorem Expansion.comparisons (h : Expansion (quotient c) t b e A B D E)
    (ht : 0 < t) (he : 0 < e) (hr : Rate (quotient c) t a) (hb : 0 < b) :
    ∀ᶠ x in around 0, Comparison c t e A B D E x.1 x.2 := by
  have h₁ : Tendsto (fun x : ℝ × ℕ => (weight t e x.1,x.2)) (around 0) (around t) :=
    ((weight_limit t he).comp tendsto_fst).prodMk tendsto_snd
  have h₂ : Tendsto (fun x : ℝ × ℕ => (weight t e x.1,invN x.2))
      (around 0) (𝓝 (origin t)) := (tendsto_pair t).comp h₁
  obtain ⟨ha,hd⟩ := h.slope hr he
  have ha' : 0 < A (origin t) := ha.symm ▸ hr.pos
  have hd' : 0 < D (origin t) := hd.symm ▸ hr.pos
  have hb' : 0 < B (origin t) := h.left.symm ▸ hb
  have he' : 0 < E (origin t) := by rw [h.right]; positivity
  filter_upwards [h₁.eventually (supported c ht),h₁.eventually ((shift t).eventually
    (supported c ht)),h₂.eventually (h.exact hr.den),h₂.eventually h.adjacent,
    h₂.eventually (h.regA.continuous.eventually (lt_mem_nhds ha')),
    h₂.eventually (h.regB.continuous.eventually (lt_mem_nhds hb')),
    h₂.eventually (h.regD.continuous.eventually (lt_mem_nhds hd')),
    h₂.eventually (h.regE.continuous.eventually (lt_mem_nhds he')),
    tendsto_snd.eventually (eventually_gt_atTop 0)]
    with x hi hi' hl hn hA hB hD hE hx
  refine ⟨hi.1,?_,?_,hA,hB,hD,hE⟩
  · rw [← show (quotient c).val (weight t e x.1) (invN x.2) = _ from hi.2]
    exact hl
  change (quotient c).val (weight t e x.1) (invN x.2) -
    (quotient c).val (weight t e x.1) (nextInv (invN x.2)) =
    (invN x.2 - nextInv (invN x.2)) * evalTest t e D E (weight t e x.1,invN x.2) at hn
  rw [invN_next hx] at hn
  exact (congrArg₂ (· - ·) hi.2.symm hi'.2.symm).trans hn

end Patterns.Weighted.CriticalOrder
