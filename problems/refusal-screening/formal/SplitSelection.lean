import SplitMorphism

/-! A successful branch test selects valid row rules and positive parts. -/
namespace Screening.Split.Packet

def actual (b : Band) (x q l : ℚ) :=
  if l<x then (if q≤x then Row.wide else Row.large)
  else if x ≤ bandLo rat b l then .flat
  else if x ≤ bandMid rat b l then middle b else .full

def Permitted (b : Band) (x q l : ℚ) (k : Row) : Prop :=
  k = actual b x q l ∨ (l < x ∧ q ≤ x ∧ k=Row.large)

variable {p : Six ℕ} {f g : Poly} {x y : ℚ}

theorem Eval.isN (e : Eval p f x) {n : ℕ} (h : f.isN n = true) :
    x = n := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact le_antisymm (e.le (number_eval p n) a) ((number_eval p n).le e b)

theorem eval_lo (b : Band) (e : Eval p f x) :
    Eval p (bandLo number b f) (bandLo rat b x) := by
  cases b <;> first | exact e | exact number_eval p _

theorem eval_mid (b : Band) (e : Eval p f x) :
    Eval p (bandMid number b f) (bandMid rat b x) := by
  cases b <;> first | exact e | exact number_eval p _

theorem picked {b : Band} {q l : ℚ} {u v : Poly} {w : Bool} {k : Row}
    (e : Eval p f x) (eq : Eval p u q) (el : Eval p v l)
    (h : pick b f u v w = some k) : Permitted b x q l k := by
  unfold pick at h
  split at h
  · rename_i hl
    have hn := el.lt e hl
    obtain rfl := Option.some.inj h
    split
    · rename_i ht
      exact Or.inl (by rw [actual,if_pos hn,if_pos (eq.le e (Bool.and_eq_true_iff.mp ht).2)])
    by_cases z : q ≤ x
    · exact Or.inr ⟨hn,z,rfl⟩
    exact Or.inl (by rw [actual,if_pos hn,if_neg z])
  split at h
  · rename_i hu
    left
    rw [actual,if_neg (not_lt.mpr (e.le el hu))]
    dsimp only at h
    split at h
    · rename_i a
      rw [if_pos (e.le (eval_lo b el) a)]
      exact (Option.some.inj h).symm
    split at h
    · rename_i a
      rw [if_neg (not_le.mpr ((eval_lo b el).lt e a))]
      split at h
      · rename_i c
        rw [if_pos (e.le (eval_mid b el) c)]
        exact (Option.some.inj h).symm
      split at h
      · rename_i c
        rw [if_neg (not_le.mpr ((eval_mid b el).lt e c))]
        exact (Option.some.inj h).symm
      contradiction
    contradiction
  contradiction

def Side (m : Bool) (d : ℚ) : Prop := if m then 0 ≤ d else d ≤ 0

theorem part {c : Bool → Bool} (e : Eval p f x) (h : choosePart f c = true) :
    ∃ m, Side m x ∧ c m = true := by
  unfold choosePart at h
  split at h
  · rename_i t
    exact ⟨true,e.nonneg t,h⟩
  split at h
  · rename_i t
    have z : Eval p 0 0 := by simpa using number_eval p 0
    exact ⟨false,sub_nonneg.mp ((z.minus e).nonneg t),h⟩
  rcases le_total 0 x with a|a
  · exact ⟨true,a,(Bool.and_eq_true_iff.mp h).1⟩
  exact ⟨false,a,(Bool.and_eq_true_iff.mp h).2⟩

end Screening.Split.Packet
