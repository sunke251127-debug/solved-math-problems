import SupportBox

/-! Determine which ends are occupied before reading the higher positions. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem spread_zero (h : Limits r s u) (ha : 0<a) (hb : 0<b)
    (e : spread r s u (q^x) (q^a) (q^y) = spread r s u (q^i) (q^b) (q^j)) :
    Small 0 3 (head r u*(q^x-q^i)+head s u*(q^y-q^j)) := by
  rw [spread_extra,spread_extra] at e
  have l := ((h.g.mul (mini ha)).mono (v:=1) (by norm_num)).small
    ((h.g.mul (mini hb)).mono (by norm_num))
  have f := (h.rest x y ha).small (h.rest i j hb)
  exact ((l.sub f).mono (by norm_num)).change (by linarith only [e])

theorem zeros42 (ha : 0<a) (hb : 0<b)
    (e : spread 4 4 2 (q^x) (q^a) (q^y) = spread 4 4 2 (q^i) (q^b) (q^j)) :
    hits 0 x y i j=0 := by
  have r := spread_zero limits42 ha hb e
  have z := (((Match.zero i j x y).scale weight42).off (m:=300) r
    (by norm_num)).at_zero (by ring)
  rw [hits_flip 0 x y i j] at z
  omega

theorem zero_iff (e : mark 0 i j=0) : i=0 ↔ j=0 := by
  unfold mark hit at e
  split_ifs at e <;> omega

theorem zeros63 (ha : 0<a) (hb : 0<b)
    (e : spread 6 4 3 (q^x) (q^a) (q^y) = spread 6 4 3 (q^i) (q^b) (q^j)) :
    (x=0 ↔ i=0) ∧ (y=0 ↔ j=0) := by
  have r := spread_zero limits63 hb ha e.symm
  have z := (((((Before.zero x i).scale weight63).add
    ((Before.zero y j).scale weight43)).off (m:=300) r (by norm_num))).at_zero (by ring)
  have := mark_bounds 0 x i
  have := mark_bounds 0 y j
  exact ⟨zero_iff (by omega),zero_iff (by omega)⟩

theorem zeros_mix (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    hits 0 x y i j=0 := by
  rw [mix_more,mix_more] at e
  have g := ((more_box x y ha hb).small (more_box i j hc hd)).sub
    ((less_box x y ha hb).small (less_box i j hc hd))
  have z := (((Match.zero x y i j).scale weightA).off (m:=300) g
    (by norm_num)).at_zero (by linarith only [e])
  omega

theorem left_zero (h : hits 0 0 y i j=0) : i=0 ∧ (y=0 ↔ j=0) ∨ j=0 ∧ (y=0 ↔ i=0) := by
  unfold hits mark hit at h
  split_ifs at h <;> omega

theorem no_zero (hx : 0<x) (hy : 0<y) (h : hits 0 x y i j=0) : 0<i ∧ 0<j := by
  unfold hits mark hit at h
  split_ifs at h <;> omega

end
end Hex.Honey.Low
