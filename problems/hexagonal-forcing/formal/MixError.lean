import LowBoundary

/-! With four positive gaps, all but three linear terms cost at most 30 hundredths of one digit. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

def noise (u v z p : ℝ) :=
  E*(z*u)-9*q*(u*v)-S*z+S*q*(p*v)+R*q*p

theorem mix_main (X U V Y : ℝ) :
    mix X U V Y=A*(X+Y)-R*(U+V)+K*(X*U+Y*V)+noise (X+Y) (U+V) (U*V) (X*Y) := by
  unfold mix noise
  ring

theorem noise_small {u' v' z' p' v z p : ℝ}
    (hu : Small t 2 (u-u')) (hv : Small t 2 (v-v'))
    (hz : Small t q (z-z')) (hp : Small t q (p-p'))
    (bu : Box u (q+q)) (bu' : Box u' (q+q)) (bv' : Box v' (q+q))
    (bz : Box z (q*q)) (bp : Box p (q*q)) :
    Small t (3/10) (noise u v z p-noise u' v' z' p') := by
  have f := boxE.scale (hz.near hu bz.left bz.right bu'.left bu'.right)
  have g := box9.scale (hu.near hv bu.left bu.right bv'.left bv'.right)
  have h := boxS_q.scale (hp.near hv bp.left bp.right bv'.left bv'.right)
  have w := ((((f.sub g).sub (boxS.scale hz)).add h).add (boxR_q.scale hp))
  exact (w.mono (s:=3/10) (by linarith only [qfine,q2.2])).change (by unfold noise;ring)

structure Inner (x a b y : ℕ) : Prop where
  l : 0<x
  f : 0<a
  g : 0<b
  r : 0<y

def err (x a b y : ℕ) :=
  noise (q^x+q^y) (q^a+q^b) (q^a*q^b) (q^x*q^y)

theorem err_small (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (p : Match t a b c d) :
    Small t (3/10) (err x a b y-err i c d j) :=
  noise_small f.diff p.diff (p.prod h.f h.g g.f g.g) (f.prod h.l h.r g.l g.r)
    ((tiny h.l).add (tiny h.r)) ((tiny g.l).add (tiny g.r)) ((tiny g.f).add (tiny g.g))
    ((tiny h.f).mul (tiny h.g)) ((tiny h.l).mul (tiny h.r))

theorem err_cancel
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    A*((q^x+q^y)-(q^i+q^j))-R*((q^a+q^b)-(q^c+q^d))+
      K*((q^(x+a)+q^(y+b))-(q^(i+c)+q^(j+d)))+(err x a b y-err i c d j)=0 := by
  rw [mix_main,mix_main] at e
  simp only [err,pow_add]
  linarith only [e]

theorem digit_mix (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (p : Match t a b c d) (l : Match t (x+a) (y+b) (i+c) (j+d))
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    let z := 3921*hits t x y i j -1878*hits t a b c d +3509*hits t (x+a) (y+b) (i+c) (j+d);
    -278≤z ∧ z≤278 := by
  have w := ((f.scale weightA).sub (p.scale weightR)).add (l.scale weightK)
  have z := (w.off (m:=30) (err_small h g f p) (by norm_num)).at_zero (err_cancel e)
  dsimp only
  omega

end
end Hex.Honey.Low
