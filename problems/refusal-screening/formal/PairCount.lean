import PairStep
namespace Screening.Pairs
open Finset
variable {α : Type} [LinearOrder α] [Fintype α]
variable {k n j : ℕ} {F : Fam α} {C : Finset α → Finset α}
variable {e g T : Finset α} {x : α}

theorem sumLocal (F : Fam α) (C : Finset α → Finset α) :
    ∑ e ∈ F, (localD F C e).card = (defects F C).card := by
  have q := sum_fiberwise_of_maps_to (s:=defects F C) (t:=F) (g:=fun p => p.1)
    (fun _ m => (defectH m).1) (fun _ => (1:ℕ))
  simpa [localD] using q

omit [Fintype α] in
theorem Sys.sumNeigh (s : Sys F C k n) (f : Finset α → ℕ) :
    ∑ e ∈ F, ∑ g ∈ neigh F e, f g ≤ k*n*(∑ g ∈ F, f g) := by
  classical
  unfold neigh
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun g gm => ?_
  calc
    _ = ∑ e ∈ F, if near g e then f g else 0 := by
      refine sum_congr rfl fun e _ => ?_
      simp only [show near e g ↔ near g e from ⟨near.sym,near.sym⟩]
    _ = (neigh F g).card * f g := by rw [←sum_filter]; simp [neigh]
    _ ≤ _ := Nat.mul_le_mul_right _ (s.neighSize gm)

def coeff (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^k*(j+1)+k*coeff k j

def total (F : Fam α) (C : Finset α → Finset α) (k j : ℕ) :=
  ∑ e ∈ F, (gap F C k j e).card

theorem Sys.countStep (s : Sys F C k n) (hn : 0<n) (j : ℕ) :
    total F C k (j+1) ≤
      (defects F C).card * (2^k*((j+1)*n^j)) + k*n*(total F C k j) := by
  have l := sum_le_sum (s:=F) (fun _ m => s.advanceBound m j hn)
  rw [sum_add_distrib,←sum_mul,sumLocal] at l
  exact l.trans (Nat.add_le_add_left (s.sumNeigh (fun g => (gap F C k j g).card)) _)

theorem Sys.walk (s : Sys F C k n) (hn : 0<n) (j : ℕ) :
    n * total F C k j ≤ coeff k j * (defects F C).card * n^j := by
  induction j with
  | zero =>
    have z : total F C k 0=0 := by
      refine sum_eq_zero fun e em => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro T m
      obtain ⟨tm,tn,q⟩ := mem_filter.mp m
      have sub : T ⊆ e := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      have eq := eq_of_subset_of_card_le sub
        (le_of_eq ((s.size e em).trans (mem_powersetCard.mp tm).2.symm))
      exact tn (eq.symm ▸ em)
    simp [z]
  | succ j ih =>
    let D := (defects F C).card
    calc
      _ ≤ n*(D*(2^k*((j+1)*n^j))+k*n*total F C k j) :=
        Nat.mul_le_mul_left _ (s.countStep hn j)
      _ = n*(D*(2^k*((j+1)*n^j)))+k*n*(n*total F C k j) := by
        rw [mul_add];congr 1;ac_rfl
      _ ≤ n*(D*(2^k*((j+1)*n^j)))+k*n*(coeff k j*D*n^j) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ = _ := by
        conv_rhs => rw [coeff,add_mul,add_mul,pow_succ n j]
        unfold D;congr 1 <;> ac_rfl

end Screening.Pairs
