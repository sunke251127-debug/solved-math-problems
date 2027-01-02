import Patterns.CriticalOrderDegree
import Patterns.TurningFactor

/-!
# Exact comparisons for an arbitrary order of vanishing

Put v = u/(1+u). If g is the first divided difference of f at zero,
then the difference quotient between u and v for f is g(u) plus
v times that quotient for g. This recurrence introduces no new
singular denominators. At order e+1 it gives the factors 1 and e+1.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern LastShift Polynomial Filter Topology

def evalTest (t : ℝ) (e : ℕ) (A B : Point → ℝ) (x : Point) :=
  x.2^e * B x - (x.1-t)*A x

/-- Joint factorizations for comparison with the limit and the next length. -/
structure Expansion (f : Fraction) (t b : ℝ) (e : ℕ) (A B D E : Point → ℝ) : Prop where
  regA : Regular t A
  regB : Regular t B
  regD : Regular t D
  regE : Regular t E
  same : A (origin t) = D (origin t)
  left : B (origin t) = b
  right : E (origin t) = ((e:ℝ)+1)*b
  front : ∀ z, first f z = evalTest t e A B (z,0)
  limit : ∀ᶠ x in 𝓝 (origin t),
    f.step.val x.1 x.2 = evalTest t e A B x
  adjacent : ∀ᶠ x in 𝓝 (origin t),
    f.val x.1 x.2 - f.val x.1 (nextInv x.2) =
      (x.2 - nextInv x.2)*evalTest t e D E x

variable {f : Fraction} {t b : ℝ} {e : ℕ} {A B D E : Point → ℝ}

theorem first_factor (hd : atPair t 0 f.bot ≠ 0) (he : first f t = 0) :
    ∃ H : ℝ → ℝ, Regular t (fun x => H x.1) ∧
      ∀ z, first f z = -(z-t)*H z := by
  have hh := f.step_nonzero hd
  rw [pair_zero] at hh
  rw [first,Fraction.val,pair_zero,pair_zero] at he
  have hp := (div_eq_zero_iff.mp he).resolve_right hh
  obtain ⟨g,hg,hi⟩ := weight_factor t (f.step.top.coeff 0)
  refine ⟨fun z => (-1)*g z / aeval z (f.step.bot.coeff 0),
    ((Regular.const _).mul hg).div (regular_single _) hh,?_⟩
  intro z
  have hn := hi z
  rw [hp,sub_zero] at hn
  rw [first,Fraction.val,pair_zero,pair_zero,hn]
  ring

theorem base (hd : atPair t 0 f.bot ≠ 0) (hb : first f t = b) :
    ∃ A B D E, Expansion f t b 0 A B D E := by
  refine ⟨fun _ => 0,fun x => f.step.val x.1 x.2,fun _ => 0,test f (twoCoeff f),
    Regular.const _,regular_plain _ (f.step_nonzero hd),Regular.const _,
    regular_test _ hd (regular_two _ hd),rfl,hb,?_,?_,?_,?_⟩
  · simp [test,origin,hb]
  · intro z
    simp [evalTest,first]
  · exact Eventually.of_forall fun x => by simp [evalTest]
  simpa only [evalTest,pow_zero,one_mul,mul_zero,sub_zero] using two_exact f hd

theorem adjacent_step (hd : atPair t 0 f.bot ≠ 0)
    (h : Expansion f.step t b e A B D E) :
    ∀ᶠ x in 𝓝 (origin t), f.val x.1 x.2 - f.val x.1 (nextInv x.2) =
      (x.2 - nextInv x.2) *
        (f.step.val x.1 x.2 + nextInv x.2 * evalTest t e D E x) := by
  filter_upwards [step_local Regular.snd rfl f hd,
    step_local regular_next next_zero f hd,h.adjacent] with x hu hv hx
  linear_combination hu - hv + nextInv x.2 * hx

theorem expand (hd : atPair t 0 f.bot ≠ 0) (he : first f t = 0)
    (h : Expansion f.step t b e A B D E) :
    ∃ A B D E, Expansion f t b (e+1) A B D E := by
  obtain ⟨H,hr,hh⟩ := first_factor hd he
  let A' (x : Point) := H x.1 + x.2 * A x
  let D' (x : Point) := A' x + nextInv x.2 * D x
  let E' (x : Point) := B x + E x / (1+x.2)
  have ha : Regular t A' := hr.add (Regular.snd.mul h.regA)
  have hd' : Regular t D' := ha.add (regular_next.mul h.regD)
  have he' : Regular t E' := h.regB.add (h.regE.div ((Regular.const 1).add Regular.snd)
    (by simp [origin]))
  have hl : ∀ᶠ x in 𝓝 (origin t), f.step.val x.1 x.2 = evalTest t (e+1) A' B x := by
    filter_upwards [step_local Regular.snd rfl f.step (f.step_nonzero hd),h.limit]
      with x hx hy
    rw [sub_eq_iff_eq_add.mp hx,hy,show f.step.val x.1 0 = _ from hh x.1]
    unfold evalTest A'
    rw [pow_succ]
    ring
  refine ⟨A',B,D',E',ha,h.regB,hd',he',?_,h.left,?_,?_,hl,?_⟩
  · simp [D',origin,next_zero]
  · unfold E'
    rw [h.left,h.right]
    simp only [origin,Nat.cast_add,Nat.cast_one,add_zero,div_one]
    ring
  · intro z
    rw [hh]
    simp [evalTest,A']
    ring
  filter_upwards [adjacent_step hd h,hl] with x hx hy
  rw [hx,hy]
  unfold evalTest D' E' nextInv
  rw [pow_succ]
  ring

theorem Leading.expansion (h : Leading t b e f) (hd : atPair t 0 f.bot ≠ 0) :
    ∃ A B D E, Expansion f t b e A B D E := by
  induction e generalizing f with
  | zero => exact base hd h.1
  | succ e ih =>
    obtain ⟨A,B,D,E,hr⟩ := ih (f:=f.step) h.2 (f.step_nonzero hd)
    exact expand hd h.1 hr

end Patterns.Weighted.CriticalOrder
