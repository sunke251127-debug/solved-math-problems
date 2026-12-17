import Patterns.TiltSelect
import Patterns.TiltMaximum

/-! Reduction to two geometric multipliers on subintervals.
We keep the central coefficient positive, also in the equality case. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m n k : ℕ} {a b f g : Coeffs} {r : ℝ}

def mixForm (f g b : Coeffs) (j : ℕ) : Form where
  toFun a := mix f g a b j
  map_add' a c := by simp only [mix,mul_add,Length.add_left,Pi.add_apply]
  map_smul' t a := by
    simp only [mix,convolve,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  cont := continuous_mix continuous_const continuous_const continuous_id continuous_const j

theorem Hit.slopes (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g)
    (hr : 0 < r) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ r = x*y ∧
      mix f g a b k = x*mix f g a b (k+1) ∧ mix f g a b (k+2) = y*mix f g a b (k+1) := by
  have hm := h.mid
  exact ⟨_,_,div_pos (h.low hf hg hr) hm,div_pos (h.high hf hg hr) hm,
    by rw [div_mul_div_comm,← sq,h.eq,mul_div_cancel_right₀ _ (pow_pos hm 2).ne'],
    (div_mul_cancel₀ _ hm.ne').symm,(div_mul_cancel₀ _ hm.ne').symm⟩

private theorem tangent {x y l c u : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (h : l*u ≤ x*y*c^2) (hd : y*l - x*u = 0) : l - x*c ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_of_sq_le_sq _ (mul_nonneg hx.le hc)
  apply le_of_mul_le_mul_left _ hy
  linarith only [mul_le_mul_of_nonneg_left h hx.le,congrArg (fun z => l*z) hd]

theorem Hit.localize (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g)
    (hr : 0 < r) (hu : Universal m n f g k r) :
    ∃ z, Hit m n f g k r z b ∧ Flat z := by
  obtain ⟨x,y,hx,hy,hr',hl,hh⟩ := h.slopes hf hg hr
  obtain ⟨i,j,_,hi,_⟩ := (mix_pos_iff hf hg h.left h.right).mp h.mid
  let M := mixForm f g b
  let D := y • M k - x • M (k+2)
  let E := M k - x • M (k+1)
  have hd (z : Coeffs) : D z = y*mix f g z b k - x*mix f g z b (k+2) := rfl
  have he (z : Coeffs) : E z = mix f g z b k - x*mix f g z b (k+1) := rfl
  have hd₀ : D a = 0 := by rw [hd,hl,hh]; ring
  have he₀ : E a = 0 := by rw [he,hl,sub_self]
  have hub (z : Coeffs) (hz : Row m z) (hdz : D z = 0) : E z ≤ 0 := by
    rw [he]
    exact tangent hx hy (mix_nn hf hg hz h.right _)
      (hr' ▸ hu _ _ hz h.right) ((hd z).symm.trans hdz)
  obtain ⟨z,hz,hdz,hez,hcz,hfz⟩ :=
    select_flat h.left (hi.trans_le (h.left.le_total _)) D E (M (k+1)) hd₀ he₀ hub
  rw [hd] at hdz
  rw [he] at hez
  have h₁ := sub_eq_zero.mp hez
  have h₂ : mix f g z b (k+2) = y * mix f g z b (k+1) := by
    apply mul_left_cancel₀ hx.ne'
    rw [h₁] at hdz
    linarith only [hdz]
  exact ⟨z,⟨hz,h.right,h.mid.trans_le hcz,by rw [h₁,h₂,hr']; ring⟩,hfz⟩

/-- Positive on an interval, geometric there. The interval is supplied by Row. -/
def Geo (a : Coeffs) : Prop := ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ i, 0 < a i → a i = c*t^i

theorem geometric (ha : Row m a) (hh : Flat a) (hp : ∃ i, 0 < a i) : Geo a := by
  classical
  let i := Nat.find hp
  have hi : 0 < a i := Nat.find_spec hp
  let t := if 0 < a (i+1) then a (i+1) / a i else 1
  have ht : 0 < t := by
    unfold t
    split
    · exact div_pos (by assumption) hi
    · exact zero_lt_one
  have ht' (j : ℕ) (hij : i ≤ j) (hj : 0 < a (j+1)) : a (j+1) = a j*t := by
    induction j,hij using Nat.le_induction with
    | base => rw [show t = _ by exact if_pos hj,mul_div_cancel₀ _ hi.ne']
    | succ j hij ih =>
      have hv := ha.interval (by omega : i ≤ j+1) (by omega) hi hj
      have hu := ha.interval hij (by omega) hi hj
      apply mul_left_cancel₀ hu.ne'
      rw [hh j hu hj,sq,← mul_assoc, mul_comm (a j),mul_assoc,← ih hv]
  refine ⟨a i/t^i,t,div_pos hi (pow_pos ht _),ht,?_⟩
  intro l hl
  have hil : i ≤ l := Nat.find_min' hp hl
  induction l,hil using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_pos ht _).ne']
  | succ l hil ih =>
    rw [ht' l hil hl,ih (ha.interval hil (by omega) hi hl),pow_succ,mul_assoc]

theorem max_geo (hf : Base m f) (hg : Base n g) (hr : 0 ≤ r)
    (h : ¬ Universal m n f g k r) :
    ∃ R, r < R ∧ Universal m n f g k R ∧ ∃ a b, Hit m n f g k R a b ∧ Geo a ∧ Geo b := by
  obtain ⟨R,hR,hu,a,b,hab⟩ := maximum hf hg h
  obtain ⟨u,h₁,hf₁⟩ := hab.localize hf hg (hr.trans_lt hR) hu
  obtain ⟨v,h₂,hf₂⟩ := h₁.swap.localize hg hf (hr.trans_lt hR) hu.swap
  obtain ⟨i,j,_,hi,hj⟩ := (mix_pos_iff hg hf h₂.left h₂.right).mp h₂.mid
  exact ⟨R,hR,hu,u,v,h₂.swap,geometric h₂.right hf₁ ⟨j,hj⟩,geometric h₂.left hf₂ ⟨i,hi⟩⟩

end Patterns.Relative
