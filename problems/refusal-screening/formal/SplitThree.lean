import SplitThreeGraph
import SplitThreeEmpty

/-! The exact three-cover value for every positive slack.
The upper bound quantifies over the original rank-three families.
The matching lower bound constructs such a family. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

variable {E : Fam α} {T C e : Finset α} {i j k y : α} {m : Finset α → ℕ}

theorem empty_bound (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∉ E) (q : {i,k} ∉ E) (r : {j,k} ∉ E) :
    Score E T m < target 3 s := by
  have g := decompose h l
  rw [if_neg p,if_neg q,if_neg r] at g
  have a := all_rebates h l
  have b := all_rebates h l.swap
  have c := all_rebates h l.turn
  have f := no_edges hs (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
  unfold emptyScore full correction gain at f
  omega

theorem one_bound (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∈ E) (q : {i,k} ∉ E) (r : {j,k} ∉ E) :
    Score E T m < target 3 s := by
  have g := decompose h l
  rw [if_pos p,if_neg q,if_neg r] at g
  have a := one_rebate h l p
  have b := one_rebate h l.swap (by rwa [pair_comm])
  have c := union_rebate h l.turn p
  have d := (inside h l p).1
  have f := one hs (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
  unfold full onePay at f
  omega

theorem path_bound (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∈ E) (q : {i,k} ∈ E) (r : {j,k} ∉ E) :
    Score E T m < target 3 s := by
  have g := decompose h l
  rw [if_pos p,if_pos q,if_neg r] at g
  have a := no_rebate h l p q
  have b := one_rebate h l.swap (by rwa [pair_comm])
  have c := one_rebate h l.turn (by rwa [pair_comm])
  have d := (inside h l p).2 (Or.inl q)
  have e' := (inside h l.turn.swap q).2 (Or.inl p)
  have f := path hs (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
  unfold full gain at f
  omega

theorem complete_bound (h : Covered E T m (3+s)) (l : Labels T i j k)
    (p : {i,j} ∈ E) (q : {i,k} ∈ E) (r : {j,k} ∈ E) :
    Score E T m ≤ target 3 s := by
  have g := decompose h l
  rw [if_pos p,if_pos q,if_pos r] at g
  have a := no_rebate h l p q
  have b := no_rebate h l.swap (by rwa [pair_comm]) r
  have c := no_rebate h l.turn (by rwa [pair_comm]) (by rwa [pair_comm])
  have d := (inside h l p).2 (Or.inl q)
  have e' := (inside h l.turn.swap q).2 (Or.inl p)
  have j' := (inside h l.turn.turn r).2 (Or.inl (by rwa [pair_comm]))
  have f := triangle s (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
  unfold full at f
  omega

theorem dichotomy (hs : 1 ≤ s) (h : Covered E T m (3+s)) (l : Labels T i j k) :
    Score E T m < target 3 s ∨ ({i,j} ∈ E ∧ {i,k} ∈ E ∧ {j,k} ∈ E) := by
  by_cases p : {i,j} ∈ E
  · by_cases q : {i,k} ∈ E
    · by_cases r : {j,k} ∈ E
      · exact Or.inr ⟨p,q,r⟩
      · exact Or.inl (path_bound hs h l p q r)
    · by_cases r : {j,k} ∈ E
      · exact Or.inl (path_bound hs h l.swap (by rwa [pair_comm]) r q)
      · exact Or.inl (one_bound hs h l p q r)
  · by_cases q : {i,k} ∈ E
    · by_cases r : {j,k} ∈ E
      · exact Or.inl (path_bound hs h l.turn (by rwa [pair_comm]) (by rwa [pair_comm]) p)
      · exact Or.inl (one_bound hs h l.turn.swap q p (by rwa [pair_comm]))
    · by_cases r : {j,k} ∈ E
      · exact Or.inl (one_bound hs h l.turn.turn r (by rwa [pair_comm]) (by rwa [pair_comm]))
      · exact Or.inl (empty_bound hs h l p q r)

theorem graph (hs : 1 ≤ s) (n : T.card = 3) (h : Covered E T m (3+s)) :
    Score E T m ≤ target 3 s := by
  obtain ⟨i,j,k,ij,ik,jk,u⟩ := card_eq_three.mp n
  have l : Labels T i j k := ⟨ij,ik,jk,u⟩
  rcases dichotomy hs h l with v|⟨p,q,r⟩
  · exact v.le
  · exact complete_bound h l p q r

theorem upper [Fintype α] {H : Fam α} (hs : 1 ≤ s)
    (r : Ranked H 3) (tmin : Minimum H T) (ht : T.card = 3) :
    (unionMin H (3+s)).card ≤ 5*s+10+(3*s*s+3)/4 := by
  rw [← three]
  exact liftBound r tmin (by omega) (by omega) _ (fun _ _ => graph hs ht)

theorem exact_value (hs : 1 ≤ s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {H : Fam β} {P : Finset β},
      Ranked H 3 → Minimum H P → P.card = 3 →
      (unionMin H (3+s)).card ≤ 5*s+10+(3*s*s+3)/4) ∧
    (∃ (H : Fam (Fin (5*s+10+(3*s*s+3)/4))) (P : Finset (Fin (5*s+10+(3*s*s+3)/4))),
      Ranked H 3 ∧ Minimum H P ∧ P.card = 3 ∧
      (unionMin H (3+s)).card = 5*s+10+(3*s*s+3)/4) := by
  constructor
  · intro β _ _ H P
    exact upper hs
  · rw [← three]
    exact attained (by decide) hs

end Screening.Split.Three
