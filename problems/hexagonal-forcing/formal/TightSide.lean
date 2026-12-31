import TightSpread

/-! One occupied end. The last possible comparison uses the length constraint as well as the digit bound. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem side_clear (t y j a b c d : ℕ)
    (z : -213≤3945*mark t y j+1620*mark t a c-1890*mark t b d ∧
      3945*mark t y j+1620*mark t a c-1890*mark t b d≤213) :
    mark t y j=0 ∧ mark t a c=0 ∧ mark t b d=0 := by
  have := mark_cases t y j
  have := mark_cases t a c
  have := mark_cases t b d
  omega

theorem late_sum (h : Before t a c) (f : Before t b d) (p : 0<j)
    (l : j+c+d=2*t+2) : mark t a c+mark t b d≤1 := by
  have := mark_bounds t a c
  have := mark_bounds t b d
  unfold Before at *
  unfold mark hit at *
  split_ifs at * <;> omega

theorem late_pair (h : Before t a c) (f : Before t b d) (p : 0<y) (u : 0<j)
    (l : y+a+b=2*t+2) (k : j+c+d=2*t+2) :
    -1≤mark t a c+mark t b d ∧ mark t a c+mark t b d≤1 := by
  have w := late_sum h f u k
  have z := late_sum h.flip f.flip p l
  unfold mark at *
  omega

theorem side_late (hy : 0<y) (hj : 0<j) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=2*t+2) (k : j+c+d=2*t+2)
    (f : Before t y j) (g : Before t a c) (p : Before t b d)
    (z : -670≤3945*mark t y j+1620*mark t a c-1890*mark t b d ∧
      3945*mark t y j+1620*mark t a c-1890*mark t b d≤670) :
    mark t y j=0 ∧ mark t a c=0 ∧ mark t b d=0 := by
  have x₁ := late_pair g p hy hj l k
  have x₂ := late_pair f g hb hd (by omega) (by omega)
  have x₃ := late_pair f p ha hc (by omega) (by omega)
  have := mark_cases t y j
  have := mark_cases t a c
  have := mark_cases t b d
  omega

theorem tight_one (hy : 0<y) (hj : 0<j) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=n) (k : j+c+d=n)
    (e : Tight n 50 (mix (q^0) (q^a) (q^b) (q^y)-mix (q^0) (q^c) (q^d) (q^j))) :
    mix (q^0) (q^a) (q^b) (q^y)=mix (q^0) (q^c) (q^d) (q^j) := by
  have w : q^y*q^a*q^b=q^j*q^c*q^d := by simp only [← pow_add,l,k]
  simp only [pow_zero,mix_left,w] at e
  have state (t : ℕ) (u : 2*t≤n) : Before t y j ∧ Before t a c ∧ Before t b d := by
    induction t with
    | zero => exact ⟨Before.zero _ _,Before.zero _ _,Before.zero _ _⟩
    | succ t ih =>
      obtain ⟨f,g,p⟩ := ih (by omega)
      have v := side_bound hy hj ha hb hc hd f g p
      have b₁ := ((f.scale weightY).add (g.scale weightU)).sub (p.scale weightV)
      have z := b₁.off (m:=70) v (by norm_num)
      have a₁ : mark t y j=0 ∧ mark t a c=0 ∧ mark t b d=0 := by
        by_cases h : 2*t+3≤n
        · have b₂ := z.close (m:=43) ((e.early h).change (by ring)) (by norm_num)
          exact side_clear t y j a b c d (by omega)
        have b₂ := z.close (m:=500) ((e.tip t (by omega)).change (by ring)) (by norm_num)
        exact side_late hy hj ha hb hc hd (by omega) (by omega) f g p (by omega)
      exact ⟨f.more a₁.1,g.more a₁.2.1,p.more a₁.2.2⟩
  obtain ⟨f,g,p⟩ := state (n/2) (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := finish_three hy ha hb hj hc hd f g p (by omega) (by omega)
  rfl

end
end Hex.Honey.Low
