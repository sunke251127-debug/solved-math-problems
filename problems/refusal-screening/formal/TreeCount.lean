import TreeMask

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} {A B : Finset (Test ι)} {z y : State ι}

noncomputable def word (A : Finset (Test ι)) (z : State ι) (D : A) : Bool :=
  decide (hit D.val z)

theorem word_iff : word A z=word A y ↔ agrees A z y := by
  constructor
  · intro e D hd
    simpa [word] using congrFun e ⟨D,hd⟩
  intro j
  funext D
  simp [word,j D.val D.property]

theorem binary_count {X : Type} (G : Finset X) (f : X → State ι)
    (A : Finset (Test ι)) (good : ∀ x ∈ G, ∀ y ∈ G, agrees A (f x) (f y) → x=y) :
    G.card ≤ 2^A.card := by
  have d : G.card ≤ (univ : Finset (A → Bool)).card := by
    apply card_le_card_of_injOn (fun x => word A (f x)) (fun _ _ => mem_univ _)
    intro x hx y hy eq
    exact good x hx y hy (word_iff.mp eq)
  rwa [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at d

variable {U : Finset (ι → Bool)} {n : ℕ}

def knows (A : Finset (Test ι)) (U : Finset (ι → Bool)) :=
  ∀ x y : State ι, x.1 ∈ U → y.1 ∈ U → agrees A x y → x=y

theorem residual_count {X : Type} (G : Finset X) (f : X → State ι)
    (ok : knows A U) (j : Function.Injective f) (inside : ∀ x ∈ G, (f x).1 ∈ U) (s : B ⊆ A)
    (miss : ∀ x ∈ G, ∀ D ∈ B, ¬hit D (f x)) : G.card ≤ 2^(A.card-B.card) := by
  rw [← card_sdiff_of_subset s]
  apply binary_count G f (A \ B)
  intro x hx y hy p
  apply j
  apply ok _ _ (inside x hx) (inside y hy)
  intro D hd
  by_cases h : D ∈ B
  · exact iff_of_false (miss x hx D h) (miss y hy D h)
  exact p D (mem_sdiff.mpr ⟨hd,h⟩)

theorem needs_flip (ok : knows A U) (x : ι → Bool) (hx : x ∈ U) :
    ∃ D ∈ A, detects D ∧ ∃ a, hit D (x,a) := by
  by_contra bad
  have h : agrees A (x,true) (x,false) := by
    intro D hd
    by_cases d : detects D
    · exact iff_of_false (fun a => bad ⟨D,hd,d,true,a⟩)
        (fun b => bad ⟨D,hd,d,false,b⟩)
    exact insensitive d x true false
  have j := ok _ _ hx hx h
  simp at j

theorem state_count [Fintype ι] [DecidableEq ι] : Fintype.card (State ι) = 2^(Fintype.card ι+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Nat.pow_succ]

theorem to_power (m n : ℕ) (h : 2^m ≤ 2^n) : m ≤ n := by
  by_contra no
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : n<m)).not_ge h

theorem sign_bound (ok : knows A U) (size : U.card=2^n) (s : B ⊆ A) (a : Bool)
    (miss : ∀ D ∈ B, ∀ x, ¬hit D (x,a)) :
    B.card + n ≤ A.card := by
  have p : Function.Injective (fun x : ι → Bool => (x,a)) :=
    fun _ _ e => congrArg Prod.fst e
  have v := residual_count U _ ok p (fun x hx => hx) s (fun x _ D hd => miss D hd x)
  rw [size] at v
  have g := to_power _ _ v
  have r := card_le_card s
  omega

theorem polarity_bound (ok : knows A U) (size : U.card=2^n) (s : B ⊆ A) (h : ∀ D ∈ B, detects D) :
    B.card+2*n ≤ 2*A.card := by
  let p := fun D : Test ι => ∃ x, hit D (x,true)
  have g := sign_bound ok size ((filter_subset p B).trans s) false (by
    intro D hd x a
    obtain ⟨e,y,u⟩ := mem_filter.mp hd
    obtain ⟨b,_,_,_,_,j⟩ := test_shape (h D e)
    have l : true=b := (j _ u).1
    have r : false=b := (j _ a).1
    simp_all)
  have v := sign_bound ok size ((filter_subset (fun D => ¬p D) B).trans s) true
    (fun D hd x a => (mem_filter.mp hd).2 ⟨x,a⟩)
  have w := card_filter_add_card_filter_not (s:=B) p
  omega

end Screening.TreeTests
