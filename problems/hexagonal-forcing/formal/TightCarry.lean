import TightEnd

/-! At positive gaps, the apparent carry of two units is excluded even under a perturbation. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem err_link :
    mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j)=
    A*((q^x+q^y)-(q^i+q^j))-R*((q^a+q^b)-(q^c+q^d))+
      K*((q^(x+a)+q^(y+b))-(q^(i+c)+q^(j+d)))+(err x a b y-err i c d j) := by
  rw [mix_main,mix_main]
  simp only [err,pow_add]
  ring

theorem tight_digit (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (p : Match t a b c d) (l : Match t (x+a) (y+b) (i+c) (j+d))
    (e : Small t (43/100) (mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j))) :
    let z := 3921*hits t x y i j -1878*hits t a b c d +3509*hits t (x+a) (y+b) (i+c) (j+d);
    -321≤z ∧ z≤321 := by
  rw [err_link] at e
  have w := ((f.scale weightA).sub (p.scale weightR)).add (l.scale weightK)
  have z := (w.off (m:=30) (err_small h g f p) (by norm_num)).close (m:=43) e (by norm_num)
  dsimp only
  omega

theorem tight_carry (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (p : Match t a b c d) (l : Match t (x+a) (y+b) (i+c) (j+d))
    (len : i+j+c+d=n) (e : Tight n 50 (mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j))) :
    hits t a b c d≠2 := by
  intro z
  obtain ⟨m,n₀,u,v⟩ := p.maximal z
  have px := h.l
  have py := h.r
  have pi := g.l
  have pj := g.r
  have w : hits t (x+a) (y+b) (i+c) (j+d)=0 := by
    simp only [hits,mark,hit]
    split_ifs <;> omega
  have jg := tight_digit h g f p l (e.early (by omega))
  dsimp only at jg
  have d1 := leading f (by omega)
  have d2 := (boxR.scale p.diff).bounds.2
  have d3 := sum_drop (i:=i) (j:=j) (c:=c) (d:=d) (t:=t) (by omega) (by omega) x y a b
  have d4 := (err_small h g f p).bounds.1
  have d5 := (e.little (t:=t) (by omega)).bounds.2
  rw [err_link] at d5
  linarith only [d1,d2,d3,d4,d5,base_pos t]

theorem tight_free (X Y Z : ℤ)
    (x : -2≤X ∧ X≤2) (y : -1≤Y ∧ Y≤1) (z : -2≤Z ∧ Z≤2)
    (h : -321≤3921*X-1878*Y+3509*Z ∧ 3921*X-1878*Y+3509*Z≤321) :
    X=0 ∧ Y=0 ∧ Z=0 := by
  have : X= -2 ∨ X= -1 ∨ X=0 ∨ X=1 ∨ X=2 := by omega
  have : Y= -1 ∨ Y=0 ∨ Y=1 := by omega
  have : Z= -2 ∨ Z= -1 ∨ Z=0 ∨ Z=1 ∨ Z=2 := by omega
  omega

end
end Hex.Honey.Low
