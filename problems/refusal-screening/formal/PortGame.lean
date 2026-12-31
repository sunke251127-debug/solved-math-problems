import PortExpose

/-! A side is an abstract component with an internal test and active terminals.
The game may know *all* side states before making an irreversible choice
between the two components. Only the final joining labels require a budget. -/
namespace Screening.Ports
open Finset
structure Side (A : Type) where
  S : Type
  fee : ℕ
  used : S → ℕ
  silent : S → Prop
  available : S → A → Prop
  floor : ∀ s, silent s → fee ≤ used s
  openOne : ∀ s, silent s → used s ≤ fee → ∃ a, available s a
  just : ∀ a, ∃ s, silent s ∧ used s = fee ∧ ∀ x, available s x ↔ x=a

variable {K J : Type} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]
  [Nonempty K] [Nonempty J]

def large (g : Scheme K J) (C : ℕ) : Side (K × J) where
  S := Status K J
  fee := price (Fintype.card K) (Fintype.card J) C
  used := cost
  silent s := Clear g s C
  available := active
  floor _ h := lower h
  openOne _ h x := expose h x
  just e := ⟨isolate g C e,clean g C e,isolateCost g C e,exactly g C e⟩

def small (K : Type) [Fintype K] [Nonempty K] [DecidableEq K] : Side K where
  S := Finset K
  fee := Fintype.card K-1
  used s := Fintype.card K - s.card
  silent s := s.card ≤ 1
  available s x := x ∈ s
  floor _ h := Nat.sub_le_sub_left h _
  openOne s _ h := by
    have n := Fintype.card_pos (α := K)
    exact card_pos.mp (by omega : 0 < s.card)
  just i := ⟨{i},by simp,by simp,by simp⟩

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  (L : Side A) (R : Side B)

structure World (L : Side A) (R : Side B) where
  l : L.S
  r : R.S
  blocked : Finset (A × B)

variable {L R}

def burnt (w : World L R) := L.used w.l + R.used w.r + w.blocked.card

def success (w : World L R) :=
  ¬L.silent w.l ∨ ¬R.silent w.r ∨
    ∃ a b, L.available w.l a ∧ R.available w.r b ∧ (a,b) ∉ w.blocked

omit [DecidableEq A] [DecidableEq B] in
theorem viable (w : World L R) (h : burnt w ≤ L.fee + R.fee) : success w := by
  by_cases x : L.silent w.l
  · by_cases y : R.silent w.r
    · have c := L.floor _ x
      have d := R.floor _ y
      unfold burnt at h
      obtain ⟨a,i⟩ := L.openOne _ x (by omega)
      obtain ⟨b,j⟩ := R.openOne _ y (by omega)
      have z : w.blocked = ∅ := card_eq_zero.mp (by omega)
      exact Or.inr (Or.inr ⟨a,b,i,j,by simp [z]⟩)
    · exact Or.inr (Or.inl y)
  · exact Or.inl x

def hide (w : World L R) (x : A × B) : World L R := { w with blocked := insert x w.blocked }

theorem critical (L : Side A) (R : Side B) (x : A × B) :
    ∃ w : World L R, burnt w = L.fee + R.fee ∧ w.blocked = ∅ ∧
      success w ∧ ¬success (hide w x) := by
  obtain ⟨u,h,c,a⟩ := L.just x.1
  obtain ⟨v,g,d,b⟩ := R.just x.2
  let w : World L R := ⟨u,v,∅⟩
  have k : burnt w = L.fee + R.fee := by simp [w,burnt,c,d]
  refine ⟨w,k,rfl,viable w k.le,?_⟩
  simp [success,hide,w,h,g,a,b]

omit [DecidableEq A] [DecidableEq B] in
theorem feasible (f g : World L R)
    (h : burnt f + burnt g ≤ 2*(L.fee + R.fee)+1) :
    success f ∨ success g := by
  by_cases d : burnt f ≤ L.fee + R.fee
  · exact Or.inl (viable f d)
  · exact Or.inr (viable g (by omega))

def SamePaid (Q : Finset (A × B)) (w w' : World L R) : Prop :=
    w.l=w'.l ∧ w.r=w'.r ∧ ∀ e ∈ Q, (e ∈ w.blocked ↔ e ∈ w'.blocked)

def Covers (Q : Finset (A × B)) (w z : World L R) : Prop :=
    ∀ w' : World L R, SamePaid Q w w' →
      burnt w' + burnt z ≤ 2*(L.fee+R.fee)+1 → success w'

/-- A necessary condition even with both side states revealed for free.
The success check *inside* the chosen copy is allowed full information. -/
def Safe (L : Side A) (R : Side B) (Q Q' : Finset (A × B)) : Prop :=
    ∀ w z : World L R, burnt w + burnt z ≤ 2*(L.fee+R.fee)+1 →
      Covers Q w z ∨ Covers Q' z w

lemma fails {Q : Finset (A × B)} {x : A × B} {w z : World L R}
    (u : x ∉ Q) (v : burnt w = L.fee+R.fee) (d : burnt z = L.fee+R.fee)
    (h : ¬success (hide w x)) : ¬Covers Q w z := by
  intro cover
  apply h
  apply cover
  · refine ⟨rfl,rfl,?_⟩
    intro b t
    have bne : b ≠ x := fun k => u (k ▸ t)
    simp [hide,bne]
  · have a : burnt (hide w x) ≤ burnt w + 1 := by
      have b := card_insert_le x w.blocked
      simp only [burnt,hide]
      omega
    omega

theorem allPaid [Fintype A] [Fintype B] {Q Q' : Finset (A × B)}
    (s : Safe L R Q Q') : Q = univ ∨ Q' = univ := by
  by_contra! bad
  have get (P : Finset (A × B)) (b : P ≠ univ) : ∃ x, x ∉ P := by
    by_contra! k
    apply b
    ext x
    simp [k]
  obtain ⟨x,u⟩ := get Q bad.1
  obtain ⟨y,v⟩ := get Q' bad.2
  obtain ⟨w,c,_,_,h⟩ := critical L R x
  obtain ⟨z,d,_,_,i⟩ := critical L R y
  exact (s w z (by omega)).elim (fails u c d h) (fails v d c i)

theorem amount [Fintype A] [Fintype B] {Q Q' : Finset (A × B)}
    (s : Safe L R Q Q') : Fintype.card A * Fintype.card B ≤ Q.card + Q'.card := by
  rcases allPaid s with b|b
  · rw [b,card_univ,Fintype.card_prod]
    omega
  · rw [b,card_univ,Fintype.card_prod]
    omega

theorem cubic (g : Scheme K J) (C : ℕ) {Q Q' : Finset (K × (K × J))}
    (s : Safe (small K) (large g C) Q Q') :
    Fintype.card K ^ 2 * Fintype.card J ≤ Q.card+Q'.card := by
  simpa only [Fintype.card_prod,pow_two,mul_assoc] using amount s

theorem quartic (g h : Scheme K J) (C : ℕ) {Q Q' : Finset ((K × J) × (K × J))}
    (s : Safe (large g C) (large h C) Q Q') :
    (Fintype.card K * Fintype.card J) ^ 2 ≤ Q.card+Q'.card := by
  simpa only [Fintype.card_prod,pow_two] using amount s

end Screening.Ports
