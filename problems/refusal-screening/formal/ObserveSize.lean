import ObserveCore

namespace Screening.Observation
open Finset
variable {ι : Type}

def separates (q : Query ι) (A : Finset (ι → Bool)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, same q x y → x=y

def limited (A : Finset (ι → Bool)) (L : ℕ) (S : Finset ι) (c : Bool) : Prop :=
  ∀ B ⊆ A, (∀ x ∈ B, asks S c x) → B.card ≤ L

def sparse (A : Finset (ι → Bool)) (L : ℕ) : Query ι → Prop
  | .leaf => True
  | .node S c l r => limited A L S c ∧ sparse A L l ∧ sparse A L r

theorem leaf_unique {A : Finset (ι → Bool)} (e : separates .leaf A) : A.card ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy => e _ hx _ hy trivial

theorem child_separation {A : Finset (ι → Bool)} {S : Finset ι} {c : Bool}
    {l r : Query ι} (e : separates (.node S c l r) A)
    [DecidablePred (asks S c)] :
    separates l (A.filter (asks S c)) ∧ separates r (A.filter (fun x => ¬asks S c x)) := by
  constructor
  · intro x hx y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨d,f⟩ := mem_filter.mp hy
    exact e x a y d (.inl ⟨b,f,h⟩)
  intro x hx y hy h
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨d,f⟩ := mem_filter.mp hy
  exact e x a y d (.inr ⟨b,f,h⟩)

theorem binary_bound {A : Finset (ι → Bool)} (q : Query ι) (e : separates q A) :
    A.card ≤ 2 ^ depth q := by
  classical
  induction q generalizing A with
  | leaf => exact leaf_unique e
  | node S c l r ih ir =>
    obtain ⟨a,b⟩ := child_separation e
    have h := (ih a).trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ (depth r)))
    have g := (ir b).trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (depth l) _))
    have w := card_filter_add_card_filter_not (s:=A) (asks S c)
    rw [depth,Nat.pow_succ]
    omega

theorem sparse_bound {A : Finset (ι → Bool)} {L : ℕ} (q : Query ι)
    (b : sparse A L q) {G : Finset (ι → Bool)} (g : G ⊆ A) (e : separates q G) :
    G.card ≤ depth q * L + 1 := by
  classical
  induction q generalizing G with
  | leaf => simpa only [depth,Nat.zero_mul,Nat.zero_add] using leaf_unique e
  | node S c l r _ ir =>
    obtain ⟨_,e'⟩ := child_separation e
    obtain ⟨p,_,d⟩ := b
    have a := p (G.filter (asks S c)) ((filter_subset _ _).trans g)
      (fun x hx => (mem_filter.mp hx).2)
    have f := ir d ((filter_subset _ _).trans g) e'
    have u := Nat.mul_le_mul_right L (le_max_right (depth l) (depth r))
    have w := card_filter_add_card_filter_not (s:=G) (asks S c)
    rw [depth,Nat.succ_mul]
    omega

end Screening.Observation
