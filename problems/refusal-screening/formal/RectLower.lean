import RectJoin
import RectCases
import RectPlay

/-! The two-dimensional induction.  This version does not assume a
strict staircase, a positive reserve or any lower bound on the budget. -/
namespace Screening.Rect
open scoped Classical

def Fits (P : Zone) (i : ℕ) (L : F) (A : Test) (Q : F) :=
  ∀ j t c, 1≤j → j+c≤i → Cut L A Q c j t → P j t

def Rows (P : Zone) (i h : ℕ) (L : F) (A : Test) (Q : F) :=
  ∀ t j, 1≤t → t≤h → t≤cap P i h + 1 → 1≤j → j≤i →
    j+Q.card ≤ width P i t + heavy P i h → Cut L A Q (i-j) j t

structure Strong (P : Zone) (i h : ℕ) (L : F) (A : Test) (Q : F) : Prop where
  lower : heavy P i h ≤ Q.card
  pos : ∀ t, t+Q.card ≤ cap P i h + heavy P i h → Cut L A Q 0 i t
  rows : Rows P i h L A Q

variable {P : Zone} {A Y Z : Test} {L U V Q : F} {x i h j t p b : ℕ}

theorem deficit (l : Lower P) (f : Fits P i L A Q) (rows : Rows P i h L A Q) :
    heavy P i h ≤ Q.card := by
  by_contra e
  have ch : cap P i h < h := by
    by_contra big
    have w : P i h := (cap_iff l (le_refl h)).mp (by omega)
    have zero : ∀ u v, P u v → heavy P u v = 0 := by
      intro u
      induction u with
      | zero => intro v _; simp [heavy]
      | succ u ih =>
        intro v
        induction v with
        | zero => intro _; simp [heavy]
        | succ v y =>
          intro a
          rw [heavy,if_pos a,ih _ (l.prev _ _ a),y (l.down _ _ a)]
    rw [zero _ _ w] at e; omega
  let T := cap P i h+1
  have ht : T≤h := ch
  have no : ¬P i T := fun r => by
    have a := (cap_iff l ht).mpr r
    unfold T at a; omega
  let W := width P i T
  have small : W<i := by
    have le := width_le P i T
    have hit : P W T := Nat.findGreatest_spec (P:=fun j => P j T) (Nat.zero_le i) (l.base T)
    by_contra u
    unfold W at u hit
    rw [show width P i T = i by omega] at hit
    contradiction
  have cop := rows T (W+1) (by unfold T; omega) ht (by rfl) (by omega) small
    (by unfold W; omega)
  have yes := f _ _ _ (by omega) (by omega) cop
  have larger : W+1 ≤ W := Nat.le_findGreatest small yes
  omega

theorem buildRows (l : Lower P) (a : Law A) (s : Split x U V A Y Z)
    (z : Hard (i+1) (h+1) V Z) (q : Q ⊆ insert x (U ∪ V))
    (left : Strong P (i+2) h U Y (Q ∩ U))
    (right : Strong P (i+1) (h+1) V Z (Q ∩ V)) :
    Rows P (i+2) (h+1) (insert x (U ∪ V)) A Q := by
  intro t j t1 th tm j1 ji bound
  cases t with
  | zero => omega
  | succ t =>
    have down : cap P (i+2) (h+1) ≤ cap P (i+1) (h+1) := cap_mono l _ _
    have move := rankChoice (i:=i) (h:=h) l (splitCount s q) th (by omega) bound
    rcases move with first|second|⟨unmarked,yl,nl⟩
    · exact (skipY a s (left.pos _ first)).reduce (by omega) j1 ji (by omega)
    · have wk := width_le P (i+1) (t+1)
      have rn := right.lower
      have temp := right.rows _ j t1 th (by omega) j1 (by omega) second
      exact (skipN a s temp).reduce (by omega) j1 (by omega) (by omega)
    · have unm : x ∉ Q := by intro ex; simp [ex] at unmarked
      have yc := (left.pos _ yl).reduce (d:=0) (t:=t) (by omega) j1 ji (by omega)
      match j with
      | 0 => omega
      | 1 =>
        have c := light (i:=i+1) l th t1
        have y := keepOne a s unm yc z (by omega)
        exact y.reduce (by omega) (by omega) (by omega) (by omega)
      | j+2 =>
        have n := right.rows _ (j+1) t1 th (by omega) (by omega) (by omega) (by omega)
        exact (keep a s unm yc n).reduce (by omega) (by omega) (by omega) (by omega)

theorem twoCuts (l : Lower P) (ha : Hard i h L A)
    (q : Q ⊆ L) (ok : Fits P i L A Q) : Strong P i h L A Q := by
  induction ha generalizing Q with
  | @zero k L A a =>
    constructor
    · cases k <;> simp [heavy]
    · intro t r
      have z : heavy P k 0 = 0 := by cases k <;> simp [heavy]
      have c := cap_le P k 0
      rw [show t=0 by omega]; exact vac a _ _ _ _
    · intro t j g e; omega
  | @one h L A a lb =>
    have base := baseCut a lb q
    have yes := ok _ _ _ (by omega) (by omega) base
    have c : h-Q.card ≤ cap P 1 h := Nat.le_findGreatest (by omega) yes
    have r := one_heavy l h
    constructor
    · omega
    · intro t z
      exact base.reduce (by omega) (by omega) (by omega) (by omega)
    · intro t j ht _ _ hj gj bd
      have w := width_le P 1 t
      have f : width P 1 t = 1 := by omega
      have e : P 1 t := f ▸ (show P (width P 1 t) t from
        Nat.findGreatest_spec (P:=fun j => P j t) (Nat.zero_le 1) (l.base t))
      have cap1 := (cap_iff (i:=1) (h:=h) (t:=t) l (by omega)).mpr e
      exact base.reduce (by omega) hj gj (by omega)
  | @node i h x U V A Y Z a s y z left right =>
    have ys := left (Q:=Q ∩ U) Finset.inter_subset_right
      (fun j t c jp cnt h => ok _ _ _ jp cnt (skipY a s h))
    have ns := right (Q:=Q ∩ V) Finset.inter_subset_right
      (fun j t c jp cnt h => ok _ _ _ jp (by omega) (skipN a s h))
    have rows := buildRows l a s z q ys ns
    have nn := deficit l ok rows
    refine ⟨nn,?_,rows⟩
    intro t bound
    cases t with
    | zero => exact vac a _ _ _ _
    | succ t =>
      have m := positiveChoice l (splitCount s q) ys.lower ns.lower nn bound
      rcases m with u | ⟨u,b,d⟩
      · exact skipY a s (ys.pos _ u)
      · have unm : x ∉ Q := by intro e; simp [e] at u
        exact keep a s unm (ys.pos _ b) (ns.pos _ d)

/-- An arbitrary decision tree on a hard system obeys the rectangular
recurrence, even if the first batch has no ancestor closure. -/
theorem coverLower (pos : 1≤i) (ha : Hard i h L A) (w : Play p b i L A) :
    Rec p b i h := by
  induction p generalizing i h L A b with
  | zero =>
    have low := ha.minYes ∅ (by simpa [Play] using w)
    simp only [Finset.card_empty] at low
    exact Or.inr (by omega)
  | succ p ih =>
    obtain ⟨Q,q,r,bd,run⟩ := w
    have fit : Fits (Rec p r) i L A Q := by
      intro j t c jp cnt copy
      obtain ⟨G,B,hard,play⟩ := afterFirst ha.law q run copy jp cnt
      exact ih jp hard play
    have z := (twoCuts (regular p r) ha q fit).lower
    exact ⟨r,by omega⟩

end Screening.Rect
