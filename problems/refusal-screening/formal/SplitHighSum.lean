import SplitHighParameters

/-! Incidence accounting and the final equality check. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


def loadEdge (E : Fam α) (m : Finset α → ℕ) (e : Finset α) : ℚ :=
  (m e:ℚ) + ∑ x ∈ e, (1:ℚ) / deg E x

theorem sum_load (h : PairCover E T) (m : Finset α → ℕ) :
    ∑ e ∈ E, loadEdge E m e = (total E m:ℚ) := by
  have u : (∑ x ∈ supp E, ∑ _ ∈ incident E x, (1:ℚ)/deg E x) =
      ∑ _ ∈ supp E, (1:ℚ) := by
    refine sum_congr rfl fun x p => ?_
    have a : 0 < (deg E x:ℚ) := by exact_mod_cast card_pos.mpr (has_nbr h p)
    rw [sum_const,nsmul_eq_mul,degree h]
    exact mul_div_cancel₀ 1 a.ne'
  rw [incidence_swap E (fun _ x => (1:ℚ)/deg E x),sum_const,nsmul_eq_mul,mul_one] at u
  unfold loadEdge total
  rw [sum_add_distrib,u,add_comm]
  push_cast
  rfl

theorem size_of_uniform (q : Candidate E T m t c) (le : total E m ≤ peak t c)
    (all : ∀ e ∈ E, m e=c ∧ ∀ x ∈ e, deg E x=t) : (supp E).card ≤ t+1 := by
  have d (x : α) (h : x ∈ supp E) : deg E x=t := by
    obtain ⟨e,n,u⟩ := mem_biUnion.mp h
    exact (all _ n).2 x u
  have g := incidence_swap E (fun _ _ => 1)
  have r : (∑ x ∈ supp E, ∑ _ ∈ incident E x, (1:ℚ)) = ∑ _ ∈ supp E, (t:ℚ) := by
    refine sum_congr rfl fun x p => ?_
    rw [sum_const,nsmul_eq_mul,mul_one,degree q.graph.shape]
    exact_mod_cast d x p
  have w : (∑ e ∈ E, ∑ _ ∈ e, (1:ℚ)) = ∑ _ ∈ E, (2:ℚ) := by
    refine sum_congr rfl fun e p => ?_
    rw [sum_const,nsmul_eq_mul,mul_one,(q.graph.shape _ p).1]
    norm_num
  rw [r,w,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at g
  have r1 : (supp E).card*t=E.card*2 := by exact_mod_cast g
  have z : total E m=(supp E).card+E.card*c := by
    rw [total,sum_congr rfl (fun e u => (all e u).1),sum_const,Nat.nsmul_eq_mul]
  rw [z] at le
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c*t+2)
  nlinarith [peak_eq t c,congrArg (fun i => c*i) r1]

variable [Fintype α]

def Paid (E : Fam α) (C : Finset α → Finset α) (t c : ℕ) (m : Finset α → ℕ)
    (e : Finset α) : Prop :=
  loadEdge E m e ≤ (peak t c:ℚ) * credit E C e ∧
    ((peak t c:ℚ) * credit E C e ≤ loadEdge E m e →
      m e=c ∧ ∀ x ∈ e, deg E x=t)

theorem edge_check (two : DualTest) (one : LeafTest) (q : Candidate E T m t c)
    {B w : ℕ} (p : Panel E T C B) (n : {a,v} ∈ E) (sort : deg E a ≤ deg E v)
    (f : Frame t c B (patch C {a,v}).card w) (mw : m {a,v} ≤ w) :
    Paid E C t c m {a,v} := by
  have z : loadEdge E m {a,v}=(m {a,v}:ℚ)+1/deg E a+1/deg E v := by
    rw [loadEdge,sum_pair (distinct p.cover n),add_assoc]
  have wm : (m {a,v}:ℚ) ≤ w := by exact_mod_cast mw
  have pos : (0:ℚ) ≤ peak t c := by positivity
  unfold Paid
  rw [z]
  rcases eq_or_lt_of_le (show 1 ≤ deg E a from pos_left n) with h|h
  · have r := leaf_data q p n h.symm mw
    have y := (one f r).trans_le (mul_le_mul_of_nonneg_left (one_credit p n h.symm r.centre) pos)
    rw [← h,Nat.cast_one,div_one]
    have lt : (m {a,v}:ℚ)+1+1/deg E v < (peak t c:ℚ)*credit E C {a,v} :=
      lt_of_le_of_lt (by linarith only [wm]) y
    exact ⟨lt.le,fun u => (lt.not_ge u).elim⟩
  · have r := regular_data q p n sort h
    obtain ⟨le,eq⟩ := two f r
    have y := mul_le_mul_of_nonneg_left (two_credit p n h (le_trans h sort)) pos
    refine ⟨le_trans (by linarith only [wm,le]) y,fun u => ?_⟩
    obtain ⟨a1,v1,w1⟩ := eq (by linarith only [y,u,wm])
    have h1 : (m {a,v}:ℚ) = w := by linarith only [le,y,u,wm]
    refine ⟨(by exact_mod_cast h1 : m {a,v}=w).trans w1,?_⟩
    intro x xm
    simp only [mem_insert,mem_singleton] at xm
    rcases xm with rfl|rfl <;> assumption

end Screening.Split.High
