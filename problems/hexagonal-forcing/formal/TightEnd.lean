import TightLimit

/-! Close pairs have the same number of occupied ends. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem close_zero (h : Limits r s u) (ha : 0<a) (hb : 0<b)
    (e : |spread r s u (q^x) (q^a) (q^y) - spread r s u (q^i) (q^b) (q^j)|≤1) :
    Small 0 4 (head r u*(q^x-q^i)+head s u*(q^y-q^j)) := by
  have y₁ : Small 0 1 (spread r s u (q^x) (q^a) (q^y)-spread r s u (q^i) (q^b) (q^j)) :=
    by simpa [Small] using e
  have l := ((h.g.mul (mini ha)).mono (v:=1) (by norm_num)).small
    ((h.g.mul (mini hb)).mono (by norm_num))
  have f := (h.rest x y ha).small (h.rest i j hb)
  rw [spread_extra,spread_extra] at y₁
  exact ((y₁.add (l.sub f)).mono (by norm_num)).change (by ring)

theorem close42 (ha : 0<a) (hb : 0<b)
    (e : |spread 4 4 2 (q^x) (q^a) (q^y)-spread 4 4 2 (q^i) (q^b) (q^j)|≤1) :
    hits 0 x y i j=0 := by
  have r := close_zero limits42 ha hb e
  have z := ((Match.zero x y i j).scale weight42).close (m:=400) (r.change (by ring))
    (by norm_num)
  omega

theorem close63 (ha : 0<a) (hb : 0<b)
    (e : |spread 6 4 3 (q^x) (q^a) (q^y)-spread 6 4 3 (q^i) (q^b) (q^j)|≤1) :
    (x=0 ↔ i=0) ∧ (y=0 ↔ j=0) := by
  have r := close_zero limits63 ha hb e
  have z := (((Before.zero x i).scale weight63).add
    ((Before.zero y j).scale weight43)).close (m:=400) r (by norm_num)
  have := mark_bounds 0 x i
  have := mark_bounds 0 y j
  exact ⟨zero_iff (by omega),zero_iff (by omega)⟩

theorem close_mix (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (e : |mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j)|≤1) :
    hits 0 x y i j=0 := by
  have g := ((more_box x y ha hb).small (more_box i j hc hd)).sub
    ((less_box x y ha hb).small (less_box i j hc hd))
  have p := ((Match.zero x y i j).scale weightA).off (m:=300) g (by norm_num)
  rw [mix_more,mix_more] at e
  have z := p.close (m:=100) (r:=1) (by
    unfold Small
    rw [pow_zero,mul_one]
    convert e using 2
    ring) (by norm_num)
  omega

end
end Hex.Honey.Low
