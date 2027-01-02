import SplitCover

/-! An unconditional theorem on all large prescribed covers, and therefore
on all large transversal numbers in the window. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

theorem gain_chain {r : ℕ} (rp : 3 ≤ r) (small : r < t)
    (hs : t ≤ 2*s) : target r (t+s-r)+t < target t s+r := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    have q := cover_gain (by omega : 3 ≤ t) hs
    by_cases eq : t=r
    · subst t
      rw [show r+1+s-r=s+1 by omega]
      omega
    · have c := ih (s:=s+1) (by omega) (by omega)
      rw [show t+1+s-r=t+(s+1)-r by omega]
      omega

theorem prescribed [Fintype α] (h : Covered E T m (T.card+s)) (ht : 97 ≤ T.card)
    (hs : T.card ≤ 2*s) : Score E T m ≤ target T.card s ∧
      (Score E T m = target T.card s → Optimum E T m s) := by
  obtain ⟨R,q,le⟩ := minimum_cover h.shape
  rcases le.eq_or_lt with eq|lt
  · have j : Minimum E T := ⟨hit_as_pairs h.shape,fun S a => eq ▸ q.2 S a⟩
    exact minimum_bound h j (by omega) hs
  suffices z : Score E T m < target T.card s from
    ⟨z.le,fun e => (z.ne e).elim⟩
  by_cases a : R.card < 80
  · exact tiny_cover h q a ht hs
  have c := reassign h q.1
  have k : Covered E R m (R.card+(T.card+s-R.card)) := by
    rw [show R.card+(T.card+s-R.card)=T.card+s by omega]
    exact c
  have b := (minimum_bound k q (by omega) (by omega)).1
  have d := change_cost h.shape q m
  have j := gain_chain (by omega : 3 ≤ R.card) lt hs
  omega

theorem upper [Fintype α] {H : Fam α} (ht : 97 ≤ t) (hs : t ≤ 2*s)
    (r : Ranked H 3) (q : Minimum H T) (n : T.card=t) :
    (unionMin H (t+s)).card ≤ target t s := by
  subst t
  exact liftBound r q (by omega) (by omega) _ (fun _ _ h => (prescribed h ht hs).1)

theorem exact_value (ht : 97 ≤ t) (hs : t ≤ 2*s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {H : Fam β} {P : Finset β},
      Ranked H 3 → Minimum H P → P.card=t →
      (unionMin H (t+s)).card ≤ target t s) ∧
    (∃ (H : Fam (Fin (target t s))) (P : Finset (Fin (target t s))),
      Ranked H 3 ∧ Minimum H P ∧ P.card=t ∧
      (unionMin H (t+s)).card = target t s) := by
  constructor
  · intro β _ _ H P
    exact upper ht hs
  · exact attained (by omega) (by omega)

end Screening.Split.Ordering
