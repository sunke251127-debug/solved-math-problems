import SplitHighPanel
import SplitCover

/-! The inductive statement for capped weights. Only supported vertices
are counted. A cover need only have size at most t. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


def peak (t c : ℕ) := t+1+c*(t+1).choose 2
def total (E : Fam α) (m : Finset α → ℕ) := (supp E).card + ∑ e ∈ E, m e

structure Bounded (E : Fam α) (T : Finset α) (m : Finset α → ℕ)
    (t c : ℕ) : Prop where
  graph : Covered E T m (t+c-1)
  size : T.card ≤ t
  cap : ∀ e ∈ E, m e ≤ c

structure Full (E : Fam α) (m : Finset α → ℕ) (t c : ℕ) : Prop where
  size : (supp E).card = t+1
  all : ∀ e ⊆ supp E, e.card=2 → e ∈ E
  weights : ∀ e ∈ E, m e=c

def Bound (α : Type) [LinearOrder α] (t c : ℕ) : Prop :=
  ∀ {E : Fam α} {T : Finset α} {m : Finset α → ℕ},
    Bounded E T m t c →
    total E m ≤ peak t c ∧ (peak t c ≤ total E m → Full E m t c)

theorem peak_rec (t c : ℕ) : peak (t+1) c = peak t c + c*(t+1) + 1 := by
  unfold peak
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

theorem peak_eq (t c : ℕ) : 2*peak t c=(t+1)*(c*t+2) := by
  unfold peak
  nlinarith [congrArg (fun x => c*x) (twicePairs (t+1))]

theorem peak_target (hs : 2*s ≤ t) : peak t (s+1) = target t s :=
  (boundary hs).symm

theorem full_cover (q : Full E m t c) (h : Meets E S) :
    t ≤ (S ∩ supp E).card := by
  have w : (supp E \ S).card ≤ 1 := by
    by_contra! n
    obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp n
    have sub : ({a,b} : Finset α) ⊆ supp E \ S :=
      insert_subset u (singleton_subset_iff.mpr v)
    obtain ⟨y,ym,ys⟩ := h _ (q.all _ (sub.trans sdiff_subset) (by simp [ne]))
    exact (mem_sdiff.mp (sub ym)).2 ys
  have z := card_sdiff_add_card_inter (supp E) S
  rw [inter_comm,q.size] at z
  omega

theorem in_supp (u : e ∈ E) : e ⊆ supp E :=
  fun _ h => mem_biUnion.mpr ⟨e,u,h⟩

theorem small_graph (h : Bounded E T m t c) (hc : 1 ≤ c)
    (sm : (supp E).card ≤ t+1) :
    total E m ≤ peak t c ∧ (peak t c ≤ total E m → Full E m t c) := by
  have q : E ⊆ powersetCard 2 (supp E) :=
    fun _ em => mem_powersetCard.mpr ⟨in_supp em,(h.graph.shape _ em).1⟩
  have b := card_le_card q
  rw [card_powersetCard] at b
  have n := b.trans (Nat.choose_le_choose 2 sm)
  have a : (∑ e ∈ E, m e) ≤ ∑ _ ∈ E, c := sum_le_sum h.cap
  have u := a
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at u
  have r := Nat.mul_le_mul_left c n
  unfold total peak
  refine ⟨by omega,fun eq => ?_⟩
  have s : (supp E).card=t+1 := by omega
  have z : E=powersetCard 2 (supp E) := by
    apply eq_of_subset_of_card_le q
    rw [card_powersetCard,s]
    exact Nat.le_of_mul_le_mul_left (by omega : c*(t+1).choose 2 ≤ c*E.card) hc
  refine ⟨s,fun e em sz => z.symm ▸ mem_powersetCard.mpr ⟨em,sz⟩,?_⟩
  have same : (∑ e ∈ E, m e) = ∑ _ ∈ E, c := by
    rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    omega
  exact (sum_eq_sum_iff_of_le h.cap).mp same

theorem extend_cover (h : Bounded E T m t c) (size : t ≤ (supp E).card) :
    ∃ R ⊆ supp E, R.card=t ∧ Covered E R m (t+c-1) := by
  have sm : (T ∩ supp E).card ≤ t :=
    (card_le_card inter_subset_left).trans h.size
  obtain ⟨R,sub,u,sz⟩ := exists_subsuperset_card_eq inter_subset_right sm size
  refine ⟨R,u,sz,reassign h.graph ?_⟩
  intro e m
  obtain ⟨x,xt,xe⟩ := (h.graph.shape e m).2
  exact ⟨x,xe,sub (mem_inter.mpr ⟨xt,in_supp m xe⟩)⟩

end Screening.Split.High
