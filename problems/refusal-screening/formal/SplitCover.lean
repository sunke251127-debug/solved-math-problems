import SplitMinimum
import SplitLoss

/-! A minimum cover inside any graph, and a strict bound when it is small. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

omit [LinearOrder α] in
theorem hit_as_pairs (c : PairCover E T) : Meets E T := by
  intro e m
  obtain ⟨x,xt,xe⟩ := (c e m).2
  exact ⟨x,xe,xt⟩

theorem reassign (h : Covered E T m t) (hits : Meets E R) : Covered E R m t := by
  refine ⟨?_,h.positive,h.tests⟩
  intro e m'
  obtain ⟨x,xe,xr⟩ := hits e m'
  exact ⟨(h.shape e m').1,x,xr,xe⟩

omit [LinearOrder α] in
theorem minimum_cover [Fintype α] (c : PairCover E T) :
    ∃ R : Finset α, Minimum E R ∧ R.card ≤ T.card := by
  classical
  let P := (univ : Finset (Finset α)).filter (Meets E)
  have mem (S : Finset α) : S ∈ P ↔ Meets E S := by simp [P]
  obtain ⟨R,p,low⟩ := P.exists_min_image card ⟨T,(mem T).mpr (hit_as_pairs c)⟩
  exact ⟨R,⟨(mem R).mp p,fun S h => low S ((mem S).mpr h)⟩,
         low T ((mem T).mpr (hit_as_pairs c))⟩

theorem change_cost (c : PairCover E T) (q : Minimum E R) (m : Finset α → ℕ) :
    Score E T m + R.card ≤ Score E R m + T.card := by
  have j := q.localize (hit_as_pairs c)
  rw [inter_comm] at j
  have a := card_sdiff_add_card_inter (supp E) T
  have b := card_sdiff_add_card_eq_card q.sub
  unfold Score
  omega

theorem one_per_pair (c : PairCover E T) : (supp E \ T).card ≤ E.card := by
  have sub : supp E \ T ⊆ E.biUnion (fun e => e \ T) := by
    intro u p
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    obtain ⟨e,h,j⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨e,h,mem_sdiff.mpr ⟨j,b⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _e ∈ E, 1 := by
      refine sum_le_sum fun e p => ?_
      obtain ⟨size,x,xt,xe⟩ := c e p
      have nonempty : 0 < (e ∩ T).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xe,xt⟩⟩
      have g := card_sdiff_add_card_inter e T
      omega
    _ = _ := by simp

theorem tiny_cover [Fintype α] (h : Covered E T m (T.card+s))
    (q : Minimum E R) (small : R.card < 80)
    (ht : 97 ≤ T.card) (hs : T.card ≤ 2*s) : Score E T m < target T.card s := by
  have pos : T.card < target T.card s := by
    have u := (best_range (by omega : 3 ≤ T.card) (by omega : 1 ≤ s)).1
    unfold target value
    omega
  by_cases rp : 0 < R.card
  · obtain ⟨C,w,bud⟩ := choose_tests h
    have a := (reassign h q.1).shape
    have tests : Test E (fun e => (C e).card) := by
      intro e p
      refine ⟨C e,le_rfl,w.1 _ p,?_⟩
      intro f u n
      obtain ⟨x,xf,xc⟩ := w.2 _ p f (mem_erase.mpr ⟨n,u⟩)
      exact ⟨x,xc,xf⟩
    have bound : (∑ e ∈ E, (m e+1)) ≤ target T.card s-T.card-1 := by
      refine pack_pairs rp a tests ?_
      intro e p
      have j := weighted_headroom ht hs rp (by omega) (witness_floor a q w p) (bud e p)
      omega
    rw [sum_add_distrib] at bound
    simp only [sum_const, smul_eq_mul, mul_one] at bound
    have n := one_per_pair h.shape
    unfold Score
    omega
  · have z : R=∅ := card_eq_zero.mp (by omega)
    have w : E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e p
      obtain ⟨x,_,xr⟩ := q.1 e p
      simp [z] at xr
    simpa [w,Score,supp] using pos

end Screening.Split.Ordering
