import WidePeriod

/-! Left and right powers of the ordinary step satisfy exactly
the same second-order recurrence. -/
namespace Hex.Honey.Charge
variable {R : Type} [CommRing R]

def combine (p q : R) (x y : Vec R) : Vec R :=
  ⟨p*x.a+q*y.a,p*x.b+q*y.b⟩

theorem stride_mix (p q : R) (v w : Vec R) (z : R) :
    stride (combine p q v w) z=combine p q (stride v z) (stride w z) := by
  simp only [stride,combine]
  congr 1 <;> ring

theorem wide_mix (p q : R) (v w : Vec R) (z : R) :
    wideStride (combine p q v w) z=combine p q (wideStride v z) (wideStride w z) := by
  simp only [wideStride,stride,combine]
  congr 1 <;> ring

theorem travel_mix (p q : R) (v w : Vec R) (z : R) (r : ℕ) :
    travel z (combine p q v w) r=combine p q (travel z v r) (travel z w r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [travel,ih,stride_mix];rfl

theorem finish_mix (p q : R) (v w : Vec R) (z : R) :
    finish (combine p q v w) z=p*finish v z+q*finish w z := by
  simp only [finish,combine]
  ring

set_option maxHeartbeats 1500000 in
theorem cayley (v : Vec R) (z : R) :
    stride (stride v z) z=combine (traceK z) (-detK z) (stride v z) v := by
  simp only [stride,combine,traceK,detK]
  congr 1 <;> ring

theorem moved_left (l r : ℕ) (z : R) :
    moved (l+2) r z=traceK z*moved (l+1) r z-detK z*moved l r z := by
  have h : after 0 z (l+2)=combine (traceK z) (-detK z) (after 0 z (l+1)) (after 0 z l) :=
    cayley _ _
  rw [moved,h,wide_mix,travel_mix,finish_mix,neg_mul,← sub_eq_add_neg]
  rfl

theorem moved_right (l r : ℕ) (z : R) :
    moved l (r+2) z=traceK z*moved l (r+1) z-detK z*moved l r z := by
  rw [moved,travel,travel,cayley,finish_mix,neg_mul,← sub_eq_add_neg]
  rfl

theorem migrate (l r : ℕ) (z : R) :
    moved (l+r+1) r z-moved (l+r) (r+1) z=
      detK z^r*(moved (l+1) 0 z-moved l 1 z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc l r 1]
    have e := moved_left (l+r) (r+1) z
    have f := moved_right (l+r+1) r z
    rw [e,f,pow_succ,mul_comm (detK z^r),mul_assoc,← ih]
    ring

end Hex.Honey.Charge
