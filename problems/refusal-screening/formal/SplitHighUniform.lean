import SplitNeighbors
import SplitSerial

/-! Two consecutive requirements in a uniform finite order. In the second
requirement the pool may shrink by several points. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


theorem avg_mul (S : Finset α) (f : Reading α) (k : ℚ) :
    avg ∅ S (fun o => k*f o) = k*avg ∅ S f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases n : S.Nonempty
    · apply mul_left_cancel₀ (size_pos ∅ n).ne'
      rw [average _ _ n,mul_left_comm,average _ _ n,mul_sum]
      refine sum_congr rfl fun x m => ?_
      simp only [step,notMem_empty,↓reduceIte,rate,one_mul]
      exact ih _ (erase_ssubset m) (f:=fun o => f (front x o))
    · rw [avg,if_neg n,avg,if_neg n]

def firstTwo (a v : α) (A B : Finset α) (o : α → ℕ) : Prop :=
  early a (A.erase a) o ∧ early v (B.erase v) o

noncomputable def double (a v : α) (A B : Finset α) : Reading α :=
  fun o => hit (firstTwo a v A B o)

theorem two_formula (sub : A ⊆ S) (aa : a ∈ A) (ba : B ⊆ A.erase a) (vb : v ∈ B) :
    avg ∅ S (double a v A B) = 1 / ((A.card:ℚ)*B.card) := by
  have av := (mem_erase.mp (ba vb)).1
  have l : Local A (double a v A B) := by
    intro o p g
    have bs := ba.trans (erase_subset _ _)
    unfold double firstTwo
    rw [early_same g aa (erase_subset _ _),
      early_same g (bs vb) ((erase_subset v _).trans bs)]
  have z : a ∉ B.erase v := fun h =>
    notMem_erase a A (ba (mem_erase.mp h).2)
  have act : (fun o => double a v A B (front a o)) = first v (B.erase v) := by
    funext o
    simp [double,firstTwo,first,early_here (notMem_erase _ _),early_skip z av]
  have n := size_pos ∅ (show A.Nonempty from ⟨a,aa⟩)
  have q := unif_one (ba vb) ((erase_subset v _).trans ba) (notMem_erase v B)
  have p : ((B.erase v).card:ℚ)+1=B.card := by exact_mod_cast card_erase_add_one vb
  rw [p] at q
  apply mul_left_cancel₀ n.ne'
  rw [project (empty_subset A) sub l,average _ _ ⟨a,aa⟩,sum_eq_single_of_mem a aa,act]
  · simp only [step,notMem_empty,↓reduceIte,rate,one_mul,q,size_formula (empty_subset A),
      card_empty,Nat.cast_zero,zero_div,sub_zero]
    have pos : 0 < (A.card:ℚ) := by exact_mod_cast card_pos.mpr ⟨a,aa⟩
    field_simp
  · intro x m nx
    have q0 : (fun o => double a v A B (front x o)) = fun _ => (0:ℚ) := by
      funext o
      exact hit_no (fun p => early_lost (mem_erase.mpr ⟨nx,m⟩) a o p.1)
    rw [q0,constant,mul_zero]

def firstThree (a j v : α) (A : Finset α) (o : α → ℕ) : Prop :=
  early a ((A.erase a).erase j) o ∧ early j ((A.erase a).erase j) o ∧
  early v (((A.erase a).erase j).erase v) o

noncomputable def triple (a j v : α) (A : Finset α) : Reading α :=
  fun o => hit (firstThree a j v A o)

theorem three_drop (ja : j ≠ a) (va : v ≠ a) (A : Finset α) :
    (fun o => triple a j v A (front a o)) =
      double j v (A.erase a) ((A.erase a).erase j) := by
  have n : a ∉ (A.erase a).erase j := by simp
  have w : a ∉ ((A.erase a).erase j).erase v := by simp
  funext o
  simp [triple,firstThree,double,firstTwo,early_here n,early_skip n ja,early_skip w va]

theorem three_swap (a j v : α) (A : Finset α) :
    triple a j v A = triple j a v A := by
  funext o
  simp only [triple,firstThree,erase_right_comm,and_left_comm]

def cube (h : ℚ) := h*(h-1)*(h-2)

theorem three_formula (sub : A ⊆ S) (aa : a ∈ A) (ja : j ∈ A) (va : v ∈ A)
    (aj : a ≠ j) (av : a ≠ v) (jv : j ≠ v) :
    avg ∅ S (triple a j v A) = 2 / cube A.card := by
  have u : (A.erase a).erase j ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have loc : Local A (triple a j v A) := by
    intro o p g
    unfold triple firstThree
    rw [early_same g aa u,early_same g ja u,early_same g va ((erase_subset v _).trans u)]
  have exc : j ∈ A.erase a := mem_erase.mpr ⟨aj.symm,ja⟩
  have bound (x y : α) (xm : x ∈ A) (ym : y ∈ A) (xy : x ≠ y)
      (xv : x ≠ v) (yv : y ≠ v) :
      rate (∅ : Finset α) x * avg (step ∅ x) (A.erase x)
        (fun o => triple x y v A (front x o)) =
        1 / (((A.card:ℚ)-1)*(A.card-2)) := by
    have ya' := mem_erase.mpr ⟨xy.symm,ym⟩
    have q := two_formula (Subset.refl _) ya' (Subset.refl _)
      (mem_erase.mpr ⟨yv.symm,mem_erase.mpr ⟨xv.symm,va⟩⟩)
    have p1 : ((A.erase x).card:ℚ)+1=A.card := by exact_mod_cast card_erase_add_one xm
    have p2 : (((A.erase x).erase y).card:ℚ)+1=(A.erase x).card := by
      exact_mod_cast card_erase_add_one ya'
    simp only [rate,step,notMem_empty,↓reduceIte,one_mul,three_drop xy.symm xv.symm,q]
    rw [show (((A.erase x).erase y).card:ℚ)=A.card-2 by linarith,
        show ((A.erase x).card:ℚ)=A.card-1 by linarith]
  have n := size_pos ∅ (show A.Nonempty from ⟨a,aa⟩)
  apply mul_left_cancel₀ n.ne'
  rw [project (empty_subset A) sub loc,average _ _ ⟨a,aa⟩,← add_sum_erase _ _ aa,
    ← add_sum_erase _ _ exc,bound _ _ aa ja aj av jv]
  have q := bound _ _ ja aa aj.symm jv av
  rw [three_swap j a] at q
  rw [q]
  have w : (∑ x ∈ (A.erase a).erase j, rate ∅ x * avg (step ∅ x) (A.erase x)
      (fun o => triple a j v A (front x o)))=0 := by
    refine sum_eq_zero fun x m => ?_
    have q0 : (fun o => triple a j v A (front x o)) = fun _ => (0:ℚ) := by
      funext o
      exact hit_no (fun p => early_lost m a o p.1)
    rw [q0,constant,mul_zero]
  rw [w,add_zero,size_formula (empty_subset A)]
  simp only [card_empty,Nat.cast_zero,zero_div,sub_zero,cube]
  have pos : 0 < (A.card:ℚ) := by exact_mod_cast card_pos.mpr ⟨a,aa⟩
  rw [mul_assoc (A.card:ℚ),mul_comm (A.card:ℚ) (_ * _),← div_div (2:ℚ), mul_div_cancel₀ _ pos.ne']
  ring

end Screening.Split.High
