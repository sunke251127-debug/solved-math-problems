import HitDual
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Permutation multiplicity for the part outside a support that already
needs t deletions. No skew or stability theorem is assumed. -/
namespace Screening.Hits
open Finset Equiv Screening.Pairs

lemma chooseMono {a b d k : ℕ} (p : a ≤ d) (q : b ≤ k) :
    (a+b).choose a ≤ (d+k).choose d := by
  calc
    _ ≤ (a+k).choose a := Nat.choose_le_choose a (by omega)
    _ = (a+k).choose k := Nat.choose_symm_add
    _ ≤ (d+k).choose k := Nat.choose_le_choose k (by omega)
    _ = (d+k).choose d := Nat.choose_symm_add.symm

variable {α : Type} [LinearOrder α]
  {Y C : Finset α} {F E : α → Finset α} {s d k t : ℕ} {H : Fam α}

lemma pile (π : Perm α) (loc : ∀ x ∈ Y, (F x ∩ Y).card ≤ s)
    (u : ∀ x ∈ Y, x ∈ F x) (p : ∀ x ∈ Y, Disjoint (E x) (F x))
    (meet : ∀ x ∈ Y, ∀ y ∈ Y, ∃ z ∈ F y, z=x ∨ z ∈ E x)
    (a : ∀ x ∈ Y, First π (E x) (E x ∪ F x)) : Y.card ≤ s := by
  rcases Y.eq_empty_or_nonempty with rfl | non
  · simp
  have first : ∀ x ∈ Y, ∃ z ∈ F x, ∀ w ∈ F x, π z ≤ π w := by
    intro x m
    exact (F x).exists_min_image π ⟨x,u x m⟩
  choose! z zm bound using first
  obtain ⟨y,ym,latest⟩ := Y.exists_max_image (fun x => π (z x)) non
  apply le_trans _ (loc y ym)
  apply card_le_card
  intro x xm
  refine mem_inter.mpr ⟨?_,xm⟩
  obtain ⟨v,vm,h⟩ := meet x xm y ym
  rcases h with rfl | h
  · exact vm
  have q : z x ∉ E x := fun m => disjoint_left.mp (p x xm) m (zm x xm)
  have b := a x xm v h (z x) (mem_union_right _ (zm x xm)) q
  exact False.elim ((not_lt_of_ge ((latest x xm).trans (bound y ym v vm))) b)

theorem weighted [Fintype α] (loc : ∀ x ∈ Y, (F x ∩ Y).card ≤ s)
    (u : ∀ x ∈ Y, x ∈ F x) (p : ∀ x ∈ Y, Disjoint (E x) (F x))
    (meet : ∀ x ∈ Y, ∀ y ∈ Y, ∃ z ∈ F y, z=x ∨ z ∈ E x) :
    ∑ x ∈ Y, (goods (E x) (E x ∪ F x)).card ≤ Fintype.card (Perm α) * s := by
  classical
  let P := fun x (π : Perm α) => First π (E x) (E x ∪ F x)
  calc
    _ = ∑ x ∈ Y, ∑ π : Perm α, if P x π then (1:ℕ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [←sum_filter]
        simp [goods, tests, P]
    _ ≤ ∑ _ : Perm α, s := by
        rw [sum_comm]
        refine sum_le_sum fun π _ => ?_
        rw [←sum_filter]
        simp
        apply pile (F:=F) (E:=E) π
        · intro x m
          apply le_trans _ (loc x (mem_filter.mp m).1)
          exact card_le_card fun z a => mem_inter.mpr
            ⟨(mem_inter.mp a).1,(mem_filter.mp (mem_inter.mp a).2).1⟩
        · exact fun x m => u x (mem_filter.mp m).1
        · exact fun x m => p x (mem_filter.mp m).1
        · exact fun x m y h => meet x (mem_filter.mp m).1 y (mem_filter.mp h).1
        · exact fun _ m => (mem_filter.mp m).2
    _ = _ := by simp

theorem outside [Fintype α] (r : Ranked H (d+1))
    (cap : ∀ S : Finset α, Meets H S → t ≤ (S ∩ C).card) :
    (unionMin H k \ C).card ≤ (k-t) * (d+k).choose d := by
  classical
  by_cases ne : Nonempty α
  · let Y := unionMin H k \ C
    have get : ∀ x ∈ Y, ∃ S : Finset α, MinimalHit H S ∧ S.card ≤ k ∧ x ∈ S :=
      fun _ m => mem_unionMin.mp (mem_sdiff.mp m).1
    choose! F mi fc fx using get
    have get2 : ∀ x ∈ Y, ∃ e ∈ H, x ∈ e ∧ Disjoint (e.erase x) (F x) :=
      fun x m => privateEdge (mi x m) (fx x m)
    choose! B bm bx dis using get2
    let E := fun x => (B x).erase x
    have loc : ∀ x ∈ Y, (F x ∩ Y).card ≤ k-t := by
      intro x m
      have sub : F x ∩ Y ⊆ F x \ C := by
        intro z a
        obtain ⟨i,j⟩ := mem_inter.mp a
        exact mem_sdiff.mpr ⟨i,(mem_sdiff.mp j).2⟩
      have w := card_le_card sub
      have q := card_sdiff_add_card_inter (F x) C
      have h := cap _ (mi x m).1
      have c := fc x m
      omega
    have meet : ∀ x ∈ Y, ∀ y ∈ Y, ∃ z ∈ F y, z=x ∨ z ∈ E x := by
      intro x m y u
      obtain ⟨z,a,b⟩ := (mi y u).1 _ (bm x m)
      exact ⟨z,b,or_iff_not_imp_left.mpr (fun n => mem_erase.mpr ⟨n,a⟩)⟩
    have count := weighted (E:=E) loc fx dis meet
    let N := Fintype.card (Perm α)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N from Fintype.card_pos)
    calc
      _ = ∑ _ ∈ Y, N := by simp [Y]
      _ ≤ ∑ x ∈ Y, (d+k).choose d * (goods (E x) (E x ∪ F x)).card := by
          refine sum_le_sum fun x m => ?_
          have w : (E x).card ≤ d := by
            unfold E
            rw [card_erase_of_mem (bx x m)]
            have j := r _ (bm x m)
            omega
          have q := countFirst (A:=E x) (W:=E x ∪ F x) subset_union_left
          rw [card_union_of_disjoint (dis x m)] at q
          exact q.ge.trans (Nat.mul_le_mul_right _ (chooseMono w (fc x m)))
      _ ≤ (d+k).choose d * (N*(k-t)) := by rw [←mul_sum];exact Nat.mul_le_mul_left _ count
      _ = _ := by ac_rfl
  · haveI : IsEmpty α := not_nonempty_iff.mp ne
    have w : unionMin H k \ C = ∅ := eq_empty_of_forall_notMem fun x _ => isEmptyElim x
    rw [w,card_empty];exact Nat.zero_le _

theorem gap [Fintype α] (r : Ranked H (d+1)) (sub : G ⊆ H)
    (cap : ∀ S : Finset α, Meets G S → t ≤ S.card) :
    (unionMin H k).card ≤ (supp G).card + (k-t) * (d+k).choose d := by
  have z : ∀ S : Finset α, Meets H S → t ≤ (S ∩ supp G).card := by
    intro S m
    apply cap
    intro e em
    obtain ⟨x,a,p⟩ := m _ (sub em)
    exact ⟨x,a,mem_inter.mpr ⟨p,mem_biUnion.mpr ⟨e,em,a⟩⟩⟩
  have a := outside (k:=k) r z
  have b := card_sdiff_add_card_inter (unionMin H k) (supp G)
  have c := card_le_card (inter_subset_right (s₁:=unionMin H k) (s₂:=supp G))
  omega

end Screening.Hits
