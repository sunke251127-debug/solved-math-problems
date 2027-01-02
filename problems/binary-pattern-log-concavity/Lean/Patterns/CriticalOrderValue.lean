import Patterns.CriticalOrderLength

/-!
# The gap at the winning length

Along lengths with n times the scaled weight approaching L, the
rescaled value tends to (b/L^e-a)/L. Evaluating at the discrete
minimum gives a strictly negative leading term even for e > 1.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

namespace Switches

variable {P K : ℕ} {c : Center} {t z L : ℝ} {g : ℝ → ℕ} (h : Switches P K c t)

def winningValue (z : ℝ) := trial c z (h.bestLengthAt z)
def lengthScale := rateLength h.e h.a (((h.e:ℝ)+1)*h.b)
def loss := (h.e:ℝ)*h.a / (((h.e:ℝ)+1)*h.lengthScale)

theorem lengthScale_pos : 0 < h.lengthScale :=
  rate_pos h.e h.rate.pos (mul_pos (by positivity) h.pos)

theorem loss_pos : 0 < h.loss := by
  have := h.lengthScale_pos
  have := h.order_pos
  have := h.rate.pos
  unfold loss
  positivity

theorem first_grows : Tendsto h.firstLengthAt (𝓝[>] t) atTop := by
  have hh : Tendsto h.firstAt (𝓝[>] 0) atTop :=
    h.firstCuts.grows (eventually_of_mem self_mem_nhdsWithin fun _ hx => (h.hit hx).toBracket)
  exact hh.comp (parameter_limit t h.order_pos)

theorem best_grows : Tendsto h.bestLengthAt (𝓝[>] t) atTop := by
  have hh : Tendsto h.bestAt (𝓝[>] 0) atTop :=
    h.nextCuts.grows (eventually_of_mem self_mem_nhdsWithin fun _ hx => (h.turn hx).toBracket)
  exact hh.comp (parameter_limit t h.order_pos)

private theorem rescale {u s a b : ℝ} {e : ℕ} (hp : 0 < s) :
    u/s * ((u/s)^e*b-a) = u * (u^e*b-s^e*a)/s^(e+1) := by
  rw [pow_succ,div_pow]
  field_simp

theorem along (hg : Tendsto g (𝓝[>] t) atTop) (hl : 0 < L)
    (hs : Tendsto (fun z => (g z:ℝ)*parameter t h.e z) (𝓝[>] t) (𝓝 L)) :
    Tendsto (fun z => (trial c z (g z)-reference P K z)/(parameter t h.e z)^(h.e+1))
      (𝓝[>] t) (𝓝 ((1/L)*((1/L)^h.e*h.b-h.a))) := by
  obtain ⟨A,B,D,E,hi⟩ := h.leading.expansion h.rate.den
  have hp : Tendsto (fun z => (z,invN (g z))) (𝓝[>] t) (𝓝 (origin t)) :=
    (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds
      (invN_tendsto.comp hg)
  have hu : Tendsto (fun z => invN (g z) / parameter t h.e z) (𝓝[>] t) (𝓝 (1/L)) := by
    apply (tendsto_const_nhds.div hs hl.ne').congr'
    filter_upwards with z
    simp only [Pi.div_apply,invN,div_eq_mul_inv,mul_inv_rev]
    ring
  have ha := hi.regA.continuous.tendsto.comp hp
  have hb := hi.regB.continuous.tendsto.comp hp
  rw [(hi.slope h.rate h.order_pos).1] at ha
  rw [hi.left] at hb
  have hh := hu.mul (((hu.pow h.e).mul hb).sub ha)
  have hp' : Tendsto (fun z => (z,g z)) (𝓝[>] t) (around t) :=
    (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk hg
  apply hh.congr'
  filter_upwards [hp.eventually (hi.exact h.rate.den),
    hp'.eventually (supported c h.root_pos),h.reach] with z he hv hz
  change (quotient c).val z (invN (g z)) - (quotient c).val z 0 =
    invN (g z) * evalTest t h.e A B (z,invN (g z)) at he
  rw [show (quotient c).val z (invN (g z)) = trial c z (g z) from hv.2,
    h.target.right h.root_pos h.root hz.2.le] at he
  rw [he]
  have hs' : (parameter t h.e z)^h.e = z-t :=
    radical_pow h.order_pos (sub_nonneg.mpr hz.2.le)
  simpa only [evalTest,hs',Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Function.comp_apply] using
    (rescale (e:=h.e) (a:=A (z,invN (g z))) (b:=B (z,invN (g z))) (u:=invN (g z)) hz.1.1)

theorem value_rate :
    Tendsto (fun z => (h.winningValue z-reference P K z)/(parameter t h.e z)^(h.e+1))
      (𝓝[>] t) (𝓝 (-h.loss)) := by
  have hh := h.along h.best_grows h.lengthScale_pos h.best_limit
  have hp : h.lengthScale^h.e = (((h.e:ℝ)+1)*h.b)/h.a :=
    rate_pow h.order_pos h.rate.pos (mul_pos (by positivity) h.pos)
  have ha := h.rate.pos
  have hb := h.pos
  have hl := h.lengthScale_pos
  have hi : (1/h.lengthScale)*((1/h.lengthScale)^h.e*h.b-h.a) = -h.loss := by
    rw [div_pow,one_pow,hp,loss]
    field_simp
    ring
  rw [hi] at hh
  exact hh

end Switches

end Patterns.Weighted.CriticalOrder
