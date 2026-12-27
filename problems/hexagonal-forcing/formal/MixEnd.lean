import SpreadInside

/-! Three occupied positions, one of them at the left end. The length fixes the product of the other three powers. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

def side (Y U V : ℝ) :=
  K*(Y*V)+(S-9)*q*(Y*U+Y*V)+(E-S)*(U*V)

theorem mix_left (Y U V : ℝ) :
    mix 1 U V Y=A+E*(Y*U*V)+
      ((A+R*q)*Y+(K-R-9*q)*U-(R+9*q)*V)+side Y U V := by
  unfold mix side
  ring

theorem mix_turn (X U V Y : ℝ) : mix X U V Y=mix Y V U X := by
  unfold mix
  ring

theorem side_bound (hy : 0<y) (hj : 0<j) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (f : Before t y j) (g : Before t a c) (h : Before t b d) :
    Small t (7/10) (side (q^y) (q^a) (q^b)-side (q^j) (q^c) (q^d)) := by
  have v := f.prod h hy hb hj hd
  have l := ((boxK.scale v).add (boxSq.scale ((f.prod g hy ha hj hc).add v))).add
    (boxES.scale (g.prod h ha hb hc hd))
  exact (l.mono (s:=7/10) (by linarith only [qfine])).change (by unfold side;ring)

theorem free_side (t y j a b c d : ℕ)
    (z : -170≤3945*mark t y j+1620*mark t a c-1890*mark t b d ∧
      3945*mark t y j+1620*mark t a c-1890*mark t b d≤170) :
    mark t y j=0 ∧ mark t a c=0 ∧ mark t b d=0 := by
  have := mark_cases t y j
  have := mark_cases t a c
  have := mark_cases t b d
  omega

theorem mix_one (hy : 0<y) (hj : 0<j) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=j+c+d)
    (e : mix (q^0) (q^a) (q^b) (q^y) = mix (q^0) (q^c) (q^d) (q^j)) :
    y=j ∧ a=c ∧ b=d := by
  have p : q^y*q^a*q^b=q^j*q^c*q^d := by simp only [← pow_add,l]
  simp only [pow_zero,mix_left,p] at e
  have state (t : ℕ) : Before t y j ∧ Before t a c ∧ Before t b d := by
    induction t with
    | zero => exact ⟨Before.zero _ _,Before.zero _ _,Before.zero _ _⟩
    | succ t ih =>
      have g := side_bound hy hj ha hb hc hd ih.1 ih.2.1 ih.2.2
      have f := ((ih.1.scale weightY).add (ih.2.1.scale weightU)).sub (ih.2.2.scale weightV)
      have z := (f.off (m:=70) g (by norm_num)).at_zero (by linarith only [e])
      have u := free_side t y j a b c d (by omega)
      exact ⟨ih.1.more u.1,ih.2.1.more u.2.1,ih.2.2.more u.2.2⟩
  have h := state (y+a+b+1)
  exact ⟨h.1.finish (by omega),h.2.1.finish (by omega),h.2.2.finish (by omega)⟩

theorem mix_both (l : a+b=c+d)
    (e : mix (q^0) (q^a) (q^b) (q^0) = mix (q^0) (q^c) (q^d) (q^0)) :
    Swap a b c d := by
  have p : q^a*q^b=q^c*q^d := by rw [← pow_add,← pow_add,l]
  have h : 0<K-R-18*q+S*q := by
    unfold K R S
    linarith only [q_low,q_high,q2.2]
  simp only [mix,pow_zero,p] at e
  apply power_pair
  apply mul_left_cancel₀ h.ne'
  linarith only [e]

end
end Hex.Honey.Low
