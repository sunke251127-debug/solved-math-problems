import SmallRoot

/-! A finite prefix comparison for sums of two powers. The matching
between the two occurrences is allowed to change at each stage. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {t i j a b c d : ℕ}

def hit (t i : ℕ) : ℤ := if t=i then 1 else 0
def mark (t i j : ℕ) : ℤ := hit t i-hit t j
def hits (t a b c d : ℕ) : ℤ := mark t a c+mark t b d

def Before (t i j : ℕ) : Prop := i=j ∨ (t ≤ i ∧ t≤j)
def Match (t a b c d : ℕ) : Prop :=
  Before t a c ∧ Before t b d ∨ Before t a d ∧ Before t b c
def Swap (a b c d : ℕ) : Prop := a=c ∧ b=d ∨ a=d ∧ b=c

theorem hit_bounds (t i : ℕ) : 0≤hit t i ∧ hit t i≤1 := by unfold hit;split <;> omega
theorem mark_bounds (t i j : ℕ) : -1≤mark t i j ∧ mark t i j≤1 := by
  unfold mark
  have := hit_bounds t i
  have := hit_bounds t j
  omega

theorem hits_bounds (t a b c d : ℕ) : -2≤hits t a b c d ∧ hits t a b c d≤2 := by
  have := mark_bounds t a c
  have := mark_bounds t b d
  unfold hits
  omega

theorem hits_flip (t a b c d : ℕ) : hits t c d a b= -hits t a b c d := by
  unfold hits mark
  omega

theorem hits_two (h : hits t a b c d=2) : a=t ∧ b=t ∧ c≠t ∧ d≠t := by
  unfold hits mark hit at h
  split_ifs at h <;> omega

theorem Before.flip (h : Before t i j) : Before t j i := by unfold Before at *;omega

theorem Before.more (h : Before t i j) (m : mark t i j=0) : Before (t+1) i j := by
  unfold Before at *
  unfold mark hit at m
  split_ifs at m <;> omega

theorem Match.zero (a b c d : ℕ) : Match 0 a b c d := by simp [Match,Before]

theorem Match.flip (h : Match t a b c d) : Match t c d a b := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨x.flip,y.flip⟩
  exact .inr ⟨y.flip,x.flip⟩

theorem Match.more (h : Match t a b c d) (m : hits t a b c d=0) : Match (t+1) a b c d := by
  unfold Match Before at *
  unfold hits mark hit at m
  split_ifs at m <;> omega

theorem Match.finish (h : Match t a b c d) (x : a<t) (y : b<t) : Swap a b c d := by
  unfold Match Before at h
  unfold Swap
  omega

theorem Match.maximal (h : Match t a b c d) (m : hits t a b c d=2) :
    a=t ∧ b=t ∧ t<c ∧ t<d := by
  have := hits_two m
  unfold Match Before at h
  omega

theorem Match.product (h : Match t a b c d) (x : 0<a) (_y : 0<b) (z : 0<c) (w : 0<d) :
    Before (t+1) (a+b) (c+d) := by
  unfold Match Before at h
  unfold Before
  omega

theorem Swap.flip (h : Swap a b c d) : Swap c d a b := by unfold Swap at *;omega

theorem Swap.sum (h : Swap a b c d) : a+b=c+d := by unfold Swap at h;omega

end
end Hex.Honey.Low
