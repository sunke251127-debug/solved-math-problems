import SplitHighBalance

/-! Two necessary conditions in the inductive step. The equality case of
one-vertex deletion also records all unaffected weights. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


/-- A graph still capable of matching the proposed upper bound. -/
structure Candidate (E : Fam α) (T : Finset α) (m : Finset α → ℕ)
    (t c : ℕ) : Prop extends Bounded E T m t c where
  ht : 4 ≤ t
  hc : 2 ≤ c
  high : 2*c ≤ t+1
  ih : Bound α (t-1) c
  top : peak t c ≤ total E m

theorem owner (q : Candidate E T m t c) (p : Dominates E v j)
    (n : {a,v} ∈ E) :
    c*t+c ≤ c*deg E v + (leaves E v).card + m {a,v} ∧
      (c*deg E v + (leaves E v).card + m {a,v} ≤ c*t+c →
        Full (starless E v) m (t-1) c ∧
          ∀ e ∈ (incident E v).erase {a,v}, m e=c) := by
  have b := q.graph.shape
  obtain ⟨r,eq⟩ := (star_drop b p).expense q.toBounded
    (by have := q.ht;omega) q.ih q.top
  have h : v ∈ supp E := in_supp n (by simp)
  have m1 : {a,v} ∈ incident E v := mem_filter.mpr ⟨n,by simp⟩
  have card := card_erase_add_one m1
  rw [degree b] at card
  have sc : (∑ _ ∈ (incident E v).erase {a,v}, c)+c = c*deg E v := by
    rw [sum_const,Nat.nsmul_eq_mul]
    unfold deg
    nlinarith [congrArg (fun z => c*z) card]
  have ub : ∀ e ∈ (incident E v).erase {a,v}, m e ≤ c :=
    fun e w => q.cap e (mem_filter.mp (mem_erase.mp w).2).1
  have u := sum_le_sum ub
  rw [star_toll b h,← add_sum_erase _ _ m1] at r eq
  refine ⟨by omega,fun e => ⟨eq (by omega),?_⟩⟩
  exact (sum_eq_sum_iff_of_le ub).mp (by omega)

theorem owned (q : Candidate E T m t c) (p : Dominates E v j) :
    c*t ≤ c*deg E v + (leaves E v).card := by
  have n := adjacent.mp (flip.mp p.1)
  have w := (owner q p n).1
  have k := q.cap _ n
  omega

theorem pair_gone (E : Fam α) (a v : α) :
    E \ discard E {a,v} = incident E a ∪ incident E v := by
  ext e
  simp only [discard,incident,mem_sdiff,mem_filter,mem_union,not_and]
  by_cases z : e ∈ E <;> simp [z,disjoint_insert_right]
  tauto

theorem incident_card (b : PairCover E T) (n : {a,v} ∈ E) :
    (E \ discard E {a,v}).card + 1 ≤ deg E a + deg E v := by
  have x : {a,v} ∈ incident E a ∩ incident E v := by simp [incident,n]
  have h := card_union_add_card_inter (incident E a) (incident E v)
  rw [degree b,degree b] at h
  have z := card_pos.mpr ⟨_,x⟩
  rw [pair_gone,deg,deg]
  omega

theorem isolated (q : Candidate E T m t c) (n : {a,v} ∈ E) (sm : deg E a+deg E v ≤ t) :
    ∃ j ∈ supp E, j ∉ supp (discard E {a,v}) ∧ j ∉ ({a,v} : Finset α) := by
  have u := (pair_drop n (insert_nonempty _ _)).expense q.toBounded
    (by have := q.ht;omega) q.ih q.top
  have k := incident_card q.graph.shape n
  have g := Nat.mul_le_mul_left c (k.trans sm)
  rw [Nat.mul_add,Nat.mul_one] at g
  have r : (∑ e ∈ E \ discard E {a,v}, m e) ≤ ∑ _ ∈ E \ discard E {a,v}, c :=
    sum_le_sum fun e p => q.cap e (mem_sdiff.mp p).1
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at r
  have z := u.1
  unfold toll at z
  have cnt : 2 < (supp E \ supp (discard E {a,v})).card := by have := q.hc;omega
  have bad : ¬ (supp E \ supp (discard E {a,v})) ⊆ ({a,v} : Finset α) := by
    intro h
    exact cnt.not_ge ((card_le_card h).trans (q.graph.shape _ n).1.le)
  obtain ⟨j,x,nj⟩ := not_subset.mp bad
  exact ⟨j,(mem_sdiff.mp x).1,(mem_sdiff.mp x).2,nj⟩

end Screening.Split.High
