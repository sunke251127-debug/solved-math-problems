import SplitZones

/-! A single row table satisfying all constraints of the charging argument. -/
namespace Screening.Split.Packet

open Direct Wide

structure Setting where
  b : Band
  l : ℕ
  d : ℕ
  t : ℕ
  m : ℕ
  s : ℕ
  lay : Layout b l d
  ht : 4 ≤ t
  pd : 1 ≤ d
  td : t+d=2*s+1
  bm : best t s=m+1
  ml : 4*m ≤ d+2
  mu : d ≤ 4*m+1

variable (a : Setting)

def Setting.rule (a : Setting) (x : ℕ) :=
  actual a.b x (a.t-1) a.l

def Setting.Z (a : Setting) (x : ℕ) :=
  tax rat (a.rule x) x (a.t-1) a.d a.t

def Setting.G (a : Setting) (x : ℕ) :=
  loss rat x a.d a.t (exactEta a.d a.m a.t) (a.Z x)

def Setting.R (a : Setting) (x : ℕ) :=
  den rat (a.rule x) x

def Setting.J (a : Setting) (x : ℕ) :=
  fee rat (a.rule x) (a.Z x) (a.t-1)

def Setting.rates (a : Setting) : Rates where
  a X := 2 - a.Z (X-1)/(24*a.t*a.R (X-1))
  k X := a.J (X-1)/(24*a.t*((a.t:ℚ)-1))
  l X := a.G (X-1)/(24*a.t*((a.t:ℚ)-1))

theorem Setting.htq (a : Setting) : (4:ℚ) ≤ a.t := by exact_mod_cast a.ht

theorem Setting.low (a : Setting) (x : ℕ) :
    0 ≤ loss rat x a.d a.t (exactEta a.d a.m a.t) 0 := by
  rw [curve_loss a.ht a.td a.bm]
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by decide)
  have g := maximum (s:=a.s) a.ht (by have := a.pd;have := a.td;omega) (x+1)
  push_cast at g
  exact sub_nonneg.mpr g

theorem Setting.all (a : Setting) (x : ℕ) :
    0 < a.R x ∧ 0 ≤ a.Z x ∧ a.Z x ≤ 24*a.t*a.R x ∧ a.Z x*x = a.Z x*a.R x ∧
      0 ≤ a.G x ∧ 24*((a.t:ℚ)-1) ≤ a.J x ∧ 48*((a.t:ℚ)-1)-a.J x ≤ a.Z x :=
  Ranges.build a.htq (a.lay.rule a.ml a.mu _)
    (basic_eta a.htq a.ml) (a.low x)

theorem Setting.account (a : Setting) (x : ℕ) :
    a.G x + a.Z x*(x+1) =
      24*a.t*(2*(curve a.t (a.s+2) (best a.t a.s)-curve a.t (a.s+2) ((x:ℚ)+1))) := by
  rw [← curve_loss a.ht a.td a.bm]
  unfold Setting.G loss rat
  push_cast
  ring

theorem admissible_arith {Z G J R t x D : ℚ}
    (ht : 4 ≤ t) (rp : 0 < R) (zp : 0 ≤ Z) (zm : Z ≤ 24*t*R)
    (eq : Z*x=Z*R) (gp : 0 ≤ G) (jp : 24*(t-1) ≤ J)
    (jm : 48*(t-1)-J ≤ Z) (ac : G+Z*(x+1)=24*t*D) :
    let A := 2-Z/(24*t*R)
    let K := J/(24*t*(t-1))
    let L := G/(24*t*(t-1))
    0 < A ∧ A ≤ 2 ∧ 0 ≤ L ∧ 1/t ≤ K ∧
    (2/t-K)*(t-1) ≤ (2-A)*x ∧ L*(t-1)+(2-A)*x*(x+1) ≤ D := by
  have tp : 0 < t := by linarith
  have qp : 0 < t-1 := by linarith
  have az : Z/(24*t*R) ≤ 1 := (div_le_one (by positivity)).mpr zm
  have ax : (2-(2-Z/(24*t*R)))*x=Z/(24*t) := by
    rw [sub_sub_cancel]
    field_simp
    exact eq
  dsimp only
  rw [ax]
  refine ⟨by linarith,sub_le_self _ (by positivity),by positivity,?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · apply le_of_eq
    field_simp
    linarith

theorem Setting.fits (a : Setting) (X : ℕ) (xh : 1 ≤ X) :
    admissible a.rates a.t a.s X := by
  obtain _|x := X
  · omega
  obtain ⟨rp,zp,zm,eq,gp,jp,jm⟩ := a.all x
  simp only [admissible,Setting.rates,Nat.succ_sub_one,Nat.cast_succ,add_sub_cancel_right]
  exact admissible_arith a.htq rp zp zm eq gp jp jm (a.account x)

end Screening.Split.Packet
