import ObserveSize
import Mathlib.Data.Finset.Powerset

namespace Screening.Observation
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {m u : ℕ}

def code (M : Finset ι) := fun i => decide (i ∈ M)

omit [Fintype ι] in
theorem code_injective : Function.Injective (code (ι:=ι)) := by
  intro M N h
  ext i
  have d := congrFun h i
  simpa [code] using d

def population (ι : Type) [DecidableEq ι] [Fintype ι] (m : ℕ) :=
  ((univ : Finset ι).powersetCard m).image code

theorem pop_card : (population ι m).card = (Fintype.card ι).choose m := by
  rw [population,card_image_of_injective _ code_injective,card_powersetCard,card_univ]

theorem pop_mass (x : ι → Bool) (h : x ∈ population ι m) : mass univ x=m := by
  obtain ⟨M,hm,rfl⟩ := mem_image.mp h
  have u : univ.filter (fun i => code M i=true) = M := by ext i; simp [code]
  rw [mass,u]
  exact (mem_powersetCard.mp hm).2

def out (c : Bool) (x : ι → Bool) := univ.filter (fun i => x i ≠ c)

omit [DecidableEq ι] in
theorem out_weight (size : Fintype.card ι = 2*m) (x : ι → Bool)
    (h : mass univ x=m) (c : Bool) : (out c x).card=m := by
  cases c with
  | false => simpa [mass,out] using h
  | true =>
    have j := card_filter_add_card_filter_not (s:=(univ : Finset ι)) (fun i => x i=true)
    rw [card_univ,size] at j
    unfold mass at h
    change (univ.filter (fun i => ¬ x i=true)).card = m
    omega

omit [DecidableEq ι] in
theorem out_injective (c : Bool) : Function.Injective (out (ι:=ι) c) := by
  intro x y h
  funext i
  have n : i ∈ out c x ↔ i ∈ out c y := by rw [h]
  simp only [out,mem_filter,mem_univ,true_and] at n
  cases c <;> cases u : x i <;> cases v : y i <;> simp_all

theorem containment_limit (size : Fintype.card ι = 2*m)
    (S : Finset ι) (c : Bool) (bound : (univ \ S).card ≤ m+u) :
    limited (population ι m) ((m+u).choose m) S c := by
  classical
  intro B h a
  have e : B.image (out c) ⊆ (univ \ S).powersetCard m := by
    intro C hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    refine mem_powersetCard.mpr ⟨?_,out_weight size x (pop_mass x (h hx)) c⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun p => (mem_filter.mp hi).2 (a x hx i p)⟩
  have f := card_le_card e
  rw [card_image_of_injective _ (out_injective c),card_powersetCard] at f
  exact f.trans (Nat.choose_le_choose m bound)

def sized (b : ℕ) : Query ι → Prop
  | .leaf => True
  | .node S _ l r => (univ \ S).card ≤ b ∧ sized b l ∧ sized b r

theorem sized_sparse (size : Fintype.card ι = 2*m)
    (q : Query ι) (h : sized (m+u) q) :
    sparse (population ι m) ((m+u).choose m) q := by
  induction q with
  | leaf => trivial
  | node S c l r a b =>
    obtain ⟨p,j,k⟩ := h
    exact ⟨containment_limit size S c p,a j,b k⟩

theorem containment_lower (size : Fintype.card ι = 2*m)
    (q : Query ι) (h : sized (m+u) q)
    (idn : ∀ x y : ι → Bool, mass univ x=m → mass univ y=m → same q x y → x=y) :
    (2*m).choose m ≤ depth q * ((m+u).choose m) + 1 := by
  have e : separates q (population ι m) :=
    fun x hx y hy => idn x y (pop_mass x hx) (pop_mass y hy)
  have b := sparse_bound q (sized_sparse size q h) (Subset.refl _) e
  rwa [pop_card,size] at b

end Screening.Observation
