import MixError

/-! Eliminate the possible near cancellation when two equal gaps occur at the current position. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem second_drop (h : t+2≤i) : q^i≤1/5000*q^t :=
  (base_bound h).trans (by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_right q2.2 (base_nonneg t))

theorem sum_drop (hi : t+2≤i+c) (hj : t+2≤j+d) (x y a b : ℕ) :
    -(2/100)*q^t ≤ K*((q^(x+a)+q^(y+b))-(q^(i+c)+q^(j+d))) := by
  have z : K*(q^(i+c)+q^(j+d))≤36*((1/5000)*q^t+(1/5000)*q^t) :=
    mul_le_mul boxK.right (add_le_add (second_drop hi) (second_drop hj))
      (add_nonneg (base_nonneg _) (base_nonneg _)) (by norm_num)
  have p := mul_nonneg boxK.left (add_nonneg (base_nonneg (x+a)) (base_nonneg (y+b)))
  linarith only [p,z,base_pos t]

theorem leading (h : Match t x y i j) (e : hits t x y i j=1) :
    (3817/100)*q^t≤A*((q^x+q^y)-(q^i+q^j)) := by
  have y := h.scale weightA
  rw [e] at y
  unfold Estimate at y
  have w := y.bounds.1
  norm_num at w
  linarith only [w]

theorem no_carry (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (p : Match t a b c d) (l : Match t (x+a) (y+b) (i+c) (j+d))
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    hits t a b c d≠2 := by
  intro z
  obtain ⟨m,n,u,v⟩ := p.maximal z
  have px := h.l
  have py := h.r
  have pi := g.l
  have pj := g.r
  have w : hits t (x+a) (y+b) (i+c) (j+d)=0 := by
    simp only [hits,mark,hit]
    split_ifs <;> omega
  have jg := digit_mix h g f p l e
  dsimp only at jg
  have d1 := leading f (by omega)
  have d2 := (boxR.scale p.diff).bounds.2
  have d3 := sum_drop (i:=i) (j:=j) (c:=c) (d:=d) (t:=t) (by omega) (by omega) x y a b
  have d4 := (err_small h g f p).bounds.1
  linarith only [d1,d2,d3,d4,err_cancel e,base_pos t]

theorem no_digit (X Y Z : ℤ)
    (x : -2≤X ∧ X≤2) (y : -1≤Y ∧ Y≤1) (z : -2≤Z ∧ Z≤2)
    (h : -278≤3921*X-1878*Y+3509*Z ∧ 3921*X-1878*Y+3509*Z≤278) :
    X=0 ∧ Y=0 ∧ Z=0 := by
  have : X= -2 ∨ X= -1 ∨ X=0 ∨ X=1 ∨ X=2 := by omega
  have : Y= -1 ∨ Y=0 ∨ Y=1 := by omega
  have : Z= -2 ∨ Z= -1 ∨ Z=0 ∨ Z=1 ∨ Z=2 := by omega
  omega

end
end Hex.Honey.Low
