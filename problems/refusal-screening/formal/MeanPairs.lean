import TreeLower

namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

variable {ι : Type} {A B : Finset (Test ι)} {U : Finset (ι → Bool)} {n : ℕ}

theorem bits_for_sign (ok : knows A U) (size : 2^n<2*U.card) (s : B ⊆ A) (a : Bool)
    (miss : ∀ D ∈ B, ∀ x, ¬hit D (x,a)) :
    B.card + n ≤ A.card := by
  have p : Function.Injective (fun x : ι → Bool => (x,a)) :=
    fun _ _ e => congrArg Prod.fst e
  have v := residual_count U _ ok p (fun x hx => hx) s (fun x _ D hd => miss D hd x)
  have g : n ≤ A.card-B.card := by
    by_contra eh
    have j := Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : A.card-B.card+1 ≤ n)
    rw [Nat.pow_succ] at j
    omega
  have r := card_le_card s
  omega

theorem bits_both (ok : knows A U) (size : 2^n<2*U.card) (s : B ⊆ A) (h : ∀ D ∈ B, detects D) :
    B.card+2*n ≤ 2*A.card := by
  let p := fun D : Test ι => ∃ x, hit D (x,true)
  have g := bits_for_sign ok size ((filter_subset p B).trans s) false (by
    intro D hd x a
    obtain ⟨e,y,u⟩ := mem_filter.mp hd
    obtain ⟨b,_,_,_,_,j⟩ := test_shape (h D e)
    have l : true=b := (j _ u).1
    have r : false=b := (j _ a).1
    simp_all)
  have v := bits_for_sign ok size ((filter_subset (fun D => ¬p D) B).trans s) true
    (fun D hd x a => (mem_filter.mp hd).2 ⟨x,a⟩)
  have w := card_filter_add_card_filter_not (s:=B) p
  omega

variable [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem footprint (b : legal A (2*Fintype.card ι+2+w)) :
    ((A.filter detects).biUnion positives).card ≤ (A.filter detects).card*2^w := by
  apply union_limit
  intro D hd
  obtain ⟨g,d⟩ := mem_filter.mp hd
  exact sensitive_mass d (b D g) _ (fun _ h => (mem_filter.mp h).2)

theorem pair_stats (ok : knows A U) (b : legal A (2*Fintype.card ι+2+w)) :
    ∃ k ≤ A.card, U.card ≤ k*2^w ∧ 2*U.card ≤ 2^A.card ∧
    2*U.card ≤ k*2^w + 2^(A.card-k) ∧
    ∀ n : ℕ, 2^n < 2*U.card → k+2*n ≤ 2*A.card := by
  let B := A.filter detects
  let S := B.biUnion positives
  have sub : B ⊆ A := filter_subset _ _
  have d : ∀ D ∈ B, detects D := fun D h => (mem_filter.mp h).2
  have bound : S.card ≤ B.card*2^w := footprint b
  have cov : U ⊆ S.image Prod.fst := by
    intro x hx
    obtain ⟨D,hd,e,a,v⟩ := needs_flip ok x hx
    exact mem_image.mpr ⟨(x,a),mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨hd,e⟩,mem_filter.mpr ⟨mem_univ _,v⟩⟩,rfl⟩
  have h := (card_le_card cov).trans card_image_le
  let domain := U ×ˢ (univ : Finset Bool)
  have neg := residual_count (domain \ S) id ok Function.injective_id
    (fun x hx => (mem_product.mp (mem_sdiff.mp hx).1).1) sub (by
    intro z hz D hd v
    exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨D,hd,mem_filter.mpr ⟨mem_univ _,v⟩⟩))
  have total := card_le_card (show domain ⊆ (domain \ S) ∪ S from by
    intro z hz
    by_cases p : z ∈ S
    · exact mem_union_right _ p
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,p⟩))
  have v := total.trans (card_union_le _ _)
  have g : domain.card=2*U.card := by
    unfold domain
    rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  have info : domain.card ≤ 2^A.card := by
    apply binary_count domain id A
    exact fun x hx y hy => ok _ _ (mem_product.mp hx).1 (mem_product.mp hy).1
  exact ⟨B.card,card_le_card sub,h.trans bound,by omega,by omega,
    fun _ q => bits_both ok q sub d⟩

end Screening.TreeMean
