import BatchCore
namespace Screening.BatchTwo
open Finset
variable {G : Fam} {n d s : ℕ} {P X Q B : F} {x : ℕ}

theorem residualData (g : Safe G) (r : Rank G n) (P : F) (d : ℕ) :
    ∃ Q B : ℕ → F, ∀ x, Core (rest G P x) (Q x) (B x) n d := by
  have step : ∀ x, ∃ T U, Core (rest G P x) T U n d := by
    intro x
    obtain ⟨A,h,_⟩ := avoid g P x x
    refine compress ?_ ⟨A,h⟩ d
    rintro _ ⟨C,hc,_,rfl⟩
    exact (card_le_card sdiff_subset).trans (r _ hc)
  choose Q B ok using step
  exact ⟨Q,B,ok⟩

theorem completeOne (g : Safe G) (r : Rank (rest G P x) s)
    (a : Core (rest G P x) Q B n d) :
    ∃ W : F, 4*W.card ≤ 4*(L n d*n)+(s+d)*(s+d) ∧
              Select (rest G P x) (∅ ∪ W) ∅ := by
  have obs : ∀ y, ∃ T, rest G P x T ∧ y ∉ T := by
    intro y
    obtain ⟨T,h,_,m⟩ := avoid g P x y
    exact ⟨T,h,m⟩
  choose T ht nt using obs
  have cost (y : ℕ) : (T y \ B).card + B.card ≤ s+d := by
    have eq := card_sdiff_add_card (T y) B
    have eq' := card_sdiff_add_card B (T y)
    rw [union_comm] at eq'
    have h := a.near _ (ht y)
    have t := r _ (ht y)
    omega
  let U := B.biUnion (fun y => T y \ B)
  have m : B.card ≤ s+d := by have := cost x; omega
  have u : U.card ≤ B.card*(s+d-B.card) :=
    card_biUnion_le_card_mul _ _ _ (fun y _ => by have := cost y; omega)
  have sq : 4*U.card ≤ (s+d)*(s+d) := by
    have eq : s+d = B.card + (s+d-B.card) := by omega
    have w : 4*(B.card*(s+d-B.card)) ≤ (s+d)*(s+d) := by
      calc
        _ ≤ (B.card+(s+d-B.card))*(B.card+(s+d-B.card)) := by
          have arith (i j : ℕ) : 4*(i*j) ≤ (i+j)*(i+j) := by
            rcases le_total i j with le|le
            · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
              nlinarith
            obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
            nlinarith
          exact arith _ _
        _ = _ := by rw [←eq]
    omega
  refine ⟨Q ∪ U,?_,?_⟩
  · have v := card_union_le Q U
    have := a.cost
    omega
  rw [empty_union]
  obtain ⟨C,hc,cq⟩ := a.existsC
  refine ⟨empty_subset _,⟨C,hc,Subset.trans cq subset_union_left⟩,fun y _ => ?_⟩
  by_cases yy : y ∈ B
  · refine ⟨T y,ht y,?_,nt y⟩
    intro z zm
    by_cases zb : z ∈ B
    · exact mem_union_left _ (a.sub zb)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,yy,mem_sdiff.mpr ⟨zm,zb⟩⟩)
  obtain ⟨D,h,b,z⟩ := a.miss y yy
  exact ⟨D,h,Subset.trans b subset_union_left,z⟩

theorem joint (g : Safe G) (r : Rank G n) (a : Core G P X n d)
    {Q B : ℕ → F} (data : ∀ y, Core (rest G P y) (Q y) (B y) n d) (i j : ℕ) :
    (B i ∪ B j).card ≤ n-X.card+3*d := by
  obtain ⟨T,h,k,_⟩ := avoid g P i j
  have v := residual r a i T h
  have y := (data i).near _ h
  have z := (data j).near _ k
  have incl : (B i ∪ B j) ⊆ T ∪ ((B i \ T) ∪ (B j \ T)) := by
    intro t p
    by_cases q : t ∈ T
    · exact mem_union_left _ q
    refine mem_union_right _ ?_
    rcases mem_union.mp p with m|m
    · exact mem_union_left _ (mem_sdiff.mpr ⟨m,q⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,q⟩)
  have a1 := card_le_card incl
  have a2 := card_union_le T ((B i \ T) ∪ (B j \ T))
  have a3 := card_union_le (B i \ T) (B j \ T)
  omega

theorem merge (X : F) (B : ℕ → F) (mx : ∀ i, (B i).card ≤ n)
    (pairs : ∀ i j, (B i ∪ B j).card ≤ s) :
    2*(X.biUnion B).card ≤ 2*n+X.card*s := by
  by_cases ne : X.Nonempty
  · obtain ⟨z,_,big⟩ := X.exists_max_image (fun i => (B i).card) ne
    have small : ∀ i ∈ X, (B i \ B z).card ≤ s/2 := by
      intro i im
      have v := big i im
      have p := pairs i z
      have r := card_sdiff_add_card (B i) (B z)
      have b : (B i \ B z).card ≤ (B i).card := card_le_card sdiff_subset
      omega
    let V := X.biUnion (fun i => B i \ B z)
    have incl : X.biUnion B ⊆ B z ∪ V := by
      intro y h
      obtain ⟨i,im,t⟩ := mem_biUnion.mp h
      by_cases hy : y ∈ B z
      · exact mem_union_left _ hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨t,hy⟩⟩)
    have u := (card_le_card incl).trans (card_union_le _ _)
    have h := mx z
    have c : V.card ≤ X.card*(s/2) := card_biUnion_le_card_mul _ _ _ small
    have e := Nat.mul_le_mul_left X.card (Nat.mul_div_le s 2)
    rw [← Nat.mul_assoc, Nat.mul_comm X.card 2, Nat.mul_assoc] at e
    omega
  have e : X = ∅ := not_nonempty_iff_eq_empty.mp ne
  simp [e]
end Screening.BatchTwo
