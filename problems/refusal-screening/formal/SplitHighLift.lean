import SplitHighSupport
import SplitHighInduction

/-! Lift the capped graph conclusion with its equality statement through
rank reduction and the original family of transversals. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane Screening.Split.Ordering Screening.Split.Recovery
variable {α : Type} [LinearOrder α] {T S e f X : Finset α} {a b x y : α}
variable {H G A E : Fam α} {I : Finset α → Finset α} {z : Finset α → α}
variable {t s c K : ℕ} {m : Finset α → ℕ}


theorem from_marks (p : Marked A z I (T.card+s)) (h : Meets A T)
    (ht : 3 ≤ T.card) (hs : 1 ≤ s) (high : 2*s ≤ T.card)
    (f : Full (A.image I) (Screening.Hits.mass A I) T.card (s+1)) :
    ∃ (X : Finset α) (P : Finset α → Finset α), X.card=T.card+best T.card s ∧
      Groups X T P (s+2-best T.card s) ∧ fan X T P ⊆ A := by
  obtain ⟨sub,u⟩ := restored p h ht (by omega) f
  have q : Cut A z I T T (T.card+s) 0 := by
    refine ⟨fun e m => ⟨(Cut.point p e m).1,fun t => (Cut.point p e m).2 (sub t)⟩,
      Cut.unique p,Cut.size p,Cut.inner p,Cut.outer p,?_,?_⟩
    · intro e m
      obtain ⟨x,xe,xt⟩ := u _ (mem_image_of_mem I m)
      exact ⟨x,xt,xe⟩
    · intro e m
      obtain ⟨B,c,_,n,a⟩ := Cut.localHit p e m
      exact ⟨B,c,Nat.zero_le _,n,a⟩
  have opt : Optimum (A.image I) T (Screening.Hits.mass A I) s := by
    have b : best T.card s=1 := by unfold best;omega
    have y := f.size
    have j := card_sdiff_add_card_eq_card sub
    refine ⟨sub,?_,by omega,fun e m => (f.weights e m).trans (by omega)⟩
    ext e
    rw [mem_eligible]
    exact ⟨fun m => ⟨in_supp m,((Cut.cover p) _ m).1,u e m⟩,
      fun w => f.all _ w.1 w.2.1⟩
  exact ⟨_,_,extract q opt ht hs⟩

theorem uniform_bound (g : Bound α T.card (s+1)) (ht : 3 ≤ T.card)
    (hs : 1 ≤ s) (high : 2*s ≤ T.card)
    (all : ∀ e ∈ G, e.card=3) (q : Minimum G T) (tag : Tagged G (T.card+s-1)) :
    (supp G).card ≤ target T.card s ∧ (target T.card s ≤ (supp G).card →
      ∃ (X : Finset α) (P : Finset α → Finset α), X.card=T.card+best T.card s ∧
        Groups X T P (s+2-best T.card s) ∧ fan X T P ⊆ G) := by
  obtain ⟨A,sub,z,I,p,cap,le⟩ := mark_triples all q ht hs tag
  have u := q.1.down sub
  obtain ⟨R,b⟩ := as_graph p u ht cap
  obtain ⟨k,e⟩ := g b
  rw [peak_target high] at k e
  refine ⟨le.trans k,fun n => ?_⟩
  obtain ⟨X,P,y,a,f⟩ := from_marks p u ht hs high (e (n.trans le))
  exact ⟨X,P,y,a,f.trans sub⟩

theorem high_bound [Fintype α] (one : LeafTest) (two : DualTest) (ht : 3 ≤ T.card)
    (hs : 1 ≤ s) (high : 2*s ≤ T.card)
    (r : Ranked H 3) (q : Minimum H T) :
    (unionMin H (T.card+s)).card ≤ target T.card s ∧
      ((unionMin H (T.card+s)).card=target T.card s ↔ Form H T s) := by
  obtain ⟨G,k,tag⟩ := thin H (T.card+s-1)
  have minG := q.keep k (by omega)
  have sub := keepSupp k
  rw [Nat.sub_add_cancel (show 1 ≤ T.card+s by omega)] at sub
  have card := card_le_card sub
  have rg : Ranked G 3 := fun e m => r e (k.1 m)
  by_cases all : ∀ e ∈ G, e.card=3
  · obtain ⟨u,f⟩ := uniform_bound (by_induction two one ht (by omega) (by omega))
      ht hs high all minG tag
    refine ⟨card.trans u,⟨fun eq => ?_,fun a => (sufficient ht hs a).2.2⟩⟩
    obtain ⟨X,P,size,a,fan_sub⟩ := f (eq.ge.trans card)
    have b := eq_of_subset_of_card_le sub (u.trans eq.ge)
    refine ⟨X,P,size,a,?_⟩
    have v := best_range ht hs
    exact transfer a (by omega) (by omega) (by omega) (by omega)
      r q.1 k tag fan_sub (by rw [b])
  · push Not at all
    obtain ⟨e,p,ne⟩ := all
    have small : e.card < 3 := lt_of_le_of_ne (rg e p) ne
    obtain ⟨n,F,R,m,e,f,g,z⟩ := inflate rg minG tag ⟨e,p,small⟩
    have ht' : 3 ≤ R.card := by omega
    have high' : 2*s ≤ R.card := by omega
    rw [← e] at f
    have b := (uniform_bound (by_induction two one ht' (by omega) (by omega))
      ht' hs high' g m f).1
    rw [e] at b
    have w := lt_of_le_of_lt card (z.trans_le b)
    exact ⟨w.le,⟨fun eq => (w.ne eq).elim,fun a => (sufficient ht hs a).2.2⟩⟩

theorem all_cases (one : LeafTest) (two : DualTest) (ht : 3 ≤ t) (hs : 1 ≤ s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {F : Fam β} {Q : Finset β},
      Ranked F 3 → Minimum F Q → Q.card=t →
      (unionMin F (t+s)).card ≤ target t s ∧
      ((unionMin F (t+s)).card=target t s ↔ Form F Q s)) ∧
    (∃ (F : Fam (Fin (target t s))) (Q : Finset (Fin (target t s))),
      Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧
      (unionMin F (t+s)).card=target t s) := by
  rcases le_total t (2*s) with side|side
  · exact Direct.middle ht hs (Or.inr side)
  refine ⟨?_,attained ht hs⟩
  intro β _ _ F Q h q e
  subst t
  exact high_bound one two ht hs side h q

end Screening.Split.High
