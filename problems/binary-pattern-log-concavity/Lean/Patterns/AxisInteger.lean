import Patterns.AxisRatio

/-!
# An integer sign test for rational weights

This is the recurrence used in critical.py. The two mass registers are
homogeneous in the denominator. The other two register the total number
of double tiles with multiplicity. The correctness theorem identifies
the resulting integer difference with a positive multiple of the
first correction of the original word counts.
-/

namespace Patterns.Weighted.Axis.IntegerTest
open Family Eventual

structure State where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

def advance (A B : ℕ) (r : State) : State :=
  ⟨r.y,A*r.y+B*r.x,r.v,A*r.v+B*(r.x+r.u)⟩

def run (A B : ℕ) : ℕ → State
  | 0 => ⟨1,A,0,0⟩
  | n+1 => advance A B (run A B n)

/-- For j = n+1 this computes the integer whose sign is tested at N/d. -/
def value (P n N d : ℕ) : ℤ :=
  let r := run (P*d) (N*d) n
  let s := advance (P*d) (N*d) r
  let pos := (P+2)*r.x*r.y*s.y + 2*(n+2)*r.v*r.x*s.y
  let neg := (n+1)*r.u*r.y*s.y + (n+3)*s.v*r.x*r.y
  (pos : ℤ) - neg

noncomputable section
variable {Z : ℝ} (m : Model Z) {P n N d : ℕ}

private def tiles (k : ℕ) : ℝ :=
  k*(m.p+1)/2 * mass m k - cost m k

private theorem tiles_step (i : ℕ) :
    tiles m (i+2) = m.p * tiles m (i+1) + m.z * (mass m i + tiles m i) := by
  unfold tiles
  rw [mass.eq_3,cost.eq_3]
  push_cast
  ring

private theorem registers (hp : m.p = P) (hz : m.z = (N:ℝ)/d)
    (hb : m.boundary = 0) (hd : 1 ≤ d) (i : ℕ) :
    let r := run (P*d) (N*d) i
    (r.x:ℝ) = (d:ℝ)^i * mass m i ∧ (r.y:ℝ) = (d:ℝ)^(i+1) * mass m (i+1) ∧
    (r.u:ℝ) = (d:ℝ)^i * tiles m i ∧ (r.v:ℝ) = (d:ℝ)^(i+1) * tiles m (i+1) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  induction i with
  | zero =>
    simp [run,tiles,mass,cost,hb,hp]
    ring_nf
    simp
  | succ i ih =>
    obtain ⟨hx,hy,hu,hv⟩ := ih
    dsimp only [run,advance]
    refine ⟨hy,?_,hv,?_⟩
    · push_cast
      rw [hx,hy,mass.eq_3,hp,hz,pow_succ,pow_succ]
      field_simp
      ring
    · push_cast
      rw [hx,hu,hv,tiles_step,hp,hz,pow_succ,pow_succ]
      field_simp
      ring

private theorem normalized (i : ℕ) {x u : ℕ}
    (hx : (x:ℝ) = (d:ℝ)^i * mass m i) (hu : (u:ℝ) = (d:ℝ)^i * tiles m i) (hd : 1 ≤ d) :
    0 < (x:ℝ) ∧ meanCost m i = i*(m.p+1)/2 - (u:ℝ)/x := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm := mass_pos m i
  rw [hx,hu,meanCost,tiles]
  refine ⟨by positivity,?_⟩
  field_simp
  ring

private theorem bend_expand (w : Family Z) (hb : w.base = true) (hs : w.start = true)
    (n : ℕ) :
    bend w (n+1) = 1 + ((n:ℝ)+1)*meanCost w.model n + ((n:ℝ)+3)*meanCost w.model (n+2)
      - 2*((n:ℝ)+2)*meanCost w.model (n+1) := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hs]
  have he : w.model.degreeShift = 1 := by simp [Family.model,hb,hs]
  simp only [bend,wordDeficit,offsetSum,hr,he,Nat.add_one_sub_one,Nat.add_zero,
    Nat.cast_add,Nat.cast_one]
  ring

theorem correct (hp : 1 ≤ P) (ho : (n+1)%2 = 1) (N : ℕ) (hd : 1 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ (value P n N d : ℝ) = M * firstCoeff P (n+1) ((N:ℝ)/d) := by
  let w := shortest P hp ((N:ℝ)/d) (by positivity)
  have he : w.model.p = (P:ℝ) := by simp [w,shortest,Family.model]
  have hz : w.model.z = (N:ℝ)/d := rfl
  obtain ⟨hx,hy,hu,hv⟩ := registers w.model he hz rfl hd n
  obtain ⟨_,hw,_,hh⟩ := registers w.model he hz rfl hd (n+1)
  obtain ⟨px,hx'⟩ := normalized w.model _ hx hu hd
  obtain ⟨py,hy'⟩ := normalized w.model _ hy hv hd
  obtain ⟨pw,hw'⟩ := normalized w.model _ hw hh hd
  let r := run (P*d) (N*d) n
  let s := run (P*d) (N*d) (n+1)
  refine ⟨(r.x:ℝ)*r.y*s.y,mul_pos (mul_pos px py) pw,?_⟩
  have eq : bend w (n+1) = firstCoeff P (n+1) ((N:ℝ)/d) := bend_eq w rfl rfl rfl rfl ho
  rw [← eq,bend_expand w rfl rfl n,hx',hy',hw',he]
  unfold value
  dsimp only
  push_cast
  change ((P:ℝ)+2)*r.x*r.y*s.y + 2*((n:ℝ)+2)*r.v*r.x*s.y -
    (((n:ℝ)+1)*r.u*r.y*s.y + ((n:ℝ)+3)*s.v*r.x*r.y) = _
  dsimp only [r,s]
  field_simp
  ring

end
end Patterns.Weighted.Axis.IntegerTest
