import PairSum

/-! Exact upper bound once n is large as a function of k.
H may be any simultaneous upper bound on h+(n-h) choose(h,k). -/
namespace Screening.Pairs
open Finset Equiv
variable {α : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {k n H : ℕ}

theorem Sys.coverDebt (s : Sys F C k n) (r : Major k n H) (en : 4*k ≤ n)
    (z : limit k ≤ n) :
    16*(k-1)*((k-1)*(defects F C).card)*(k*Fintype.card (Perm α)) ≤
      n*(k*(H*(missing F C).card)) := by
  calc
    _ = 16*(k-1)^2*k*((defects F C).card*Fintype.card (Perm α)) := by rw [pow_two];ac_rfl
    _ ≤ 16*(k-1)^2*k*(lossK k*n^(k+1)*(missing F C).card) :=
        Nat.mul_le_mul_left _ s.loss
    _ ≤ 16*(k-1)^2*k*(lossK k*(factor k*H)*(missing F C).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (r.big en)))
    _ = limit k*(k*(H*(missing F C).card)) := by unfold limit;ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ z

theorem Sys.envelope (s : Sys F C k n) (r : Major k n H) (hk : 2 ≤ k)
    (en : 4*k ≤ n) (nn : 16 ≤ n) (z : limit k ≤ n) :
    (F.biUnion id).card + (∑ e ∈ F, (n-wid C e)) ≤ H := by
  let M := Fintype.card (Perm α)
  let W := (F.biUnion id).card
  let Q := (∑ e ∈ F, (n-wid C e))
  let A := (∑ e ∈ F, payment C n H e)
  have full : (used F C).card + (missing F C).card = M := by
    rw [add_comm]
    unfold missing M
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have bal : A + Q*M = H * (used F C).card := s.balance r
  have small : W*(n*(k*M)) ≤ n*(k*A) + n*(k*(H*(missing F C).card)) :=
    (s.bill r hk en nn).trans (Nat.add_le_add_left (s.coverDebt r en z) _)
  have pos : 0 < n*(k*M) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
    (show 0<M from Fintype.card_pos))
  apply Nat.le_of_mul_le_mul_left _ pos
  change n*(k*M)*(W+Q) ≤ n*(k*M)*H
  calc
    _ = W*(n*(k*M)) + n*(k*(Q*M)) := by rw [mul_add];congr 1 <;> ac_rfl
    _ ≤ n*(k*A) + n*(k*(H*(missing F C).card)) + n*(k*(Q*M)) :=
        Nat.add_le_add_right small _
    _ = n*(k*(A+Q*M+H*(missing F C).card)) := by simp only [mul_add];ac_rfl
    _ = _ := by rw [bal,←mul_add,full];ac_rfl

/-- Finite ground-set upper bound for a family of k-sets and disjoint
cross witnesses of size at most n-k, including all points on both sides. -/
theorem Sys.ground (s : Sys F C k n) (r : Major k n H) (hk : 2 ≤ k)
    (en : 4*k ≤ n) (nn : 16 ≤ n) (z : limit k ≤ n) :
    (F.biUnion (fun e => e ∪ C e)).card ≤ H := by
  let V := F.biUnion id
  let B (e : Finset α) := C e ∩ V
  have sh : Sys F B k n := by
    refine ⟨s.size,fun e em => (s.sep e em).mono_right inter_subset_left,?_,?_⟩
    · intro e em g gm ne
      obtain ⟨x,xg,xw⟩ := s.meet e em g gm ne
      exact ⟨x,xg,mem_inter.mpr ⟨xw,mem_biUnion.mpr ⟨g,gm,xg⟩⟩⟩
    · intro e em
      exact (card_le_card (union_subset_union (Subset.refl e)
        (show B e ⊆ C e from inter_subset_left))).trans (s.width e em)
  have aux : ∀ e ∈ F, (C e \ V).card ≤ n-wid B e := by
    intro e em
    have b : (C e \ V).card + (wid B e) ≤ n := by
      have cover := s.width e em
      rw [card_union_of_disjoint (s.sep _ em)] at cover
      have eq := card_sdiff_add_card_inter (C e) V
      unfold wid
      rw [card_union_of_disjoint (sh.sep _ em)]
      unfold B
      omega
    omega
  have sub : F.biUnion (fun e => e ∪ C e) ⊆ V ∪ F.biUnion (fun e => C e \ V) := by
    intro x xm
    by_cases xv : x ∈ V
    · exact mem_union_left _ xv
    obtain ⟨e,em,xu⟩ := mem_biUnion.mp xm
    have xc := (mem_union.mp xu).resolve_left (fun xe => xv (mem_biUnion.mpr ⟨e,em,xe⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,em,mem_sdiff.mpr ⟨xc,xv⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum aux)) V.card).trans
      (sh.envelope r hk en nn z)))
end Screening.Pairs
