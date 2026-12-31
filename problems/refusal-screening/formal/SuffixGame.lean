import Universal
import Mathlib.Data.Finset.Preimage
/-!
Finite batches on node addresses. A world is (negative addresses, required
addresses). Only the part after the last negative has to be bought.
A policy is a worst-case bound over the next batch and all possible answers.
-/
namespace Screening.Suffix
open Screening.Universal
open scoped Classical
abbrev Adr := List Bool
abbrev Fam := Set Adr → Set Adr → Prop
abbrev Lab := Set Adr
abbrev Batch := Finset Adr
abbrev pre (b : Bool) : Adr → Adr := List.cons b

theorem one (b : Bool) : Function.Injective (pre b) := by
  intro x y e
  exact (List.cons.inj e).2

def reqY (N R : Lab) : Lab := if N=∅ then insert [] (pre true '' R) else pre true '' R

inductive Word : ℕ → ℕ → Fam where
 | leaf (k) : Word k 0 ∅ ∅
 | none (n) : Word 0 (n+1) ∅ ∅
 | yes {k n N R} : Word (k+1) n N R →
    Word (k+1) (n+1) (pre true '' N) (reqY N R)
 | no {k n N R} : Word (k+1) n N R →
    Word (k+2) (n+1) (insert [] (pre false '' N)) (pre false '' R)

def Slice (A : Fam) (Q : Batch) (ans : Lab) : Fam := fun N R =>
    (∀ a ∈ Q, a ∈ N ↔ a ∈ ans) ∧ ∃ R0, A N R0 ∧ R = R0 \ (Q : Lab)

def Play : ℕ → ℕ → Fam → Prop
  | 0,_ => fun A => ∀ N R, A N R → ∀ x, x ∈ R → False
  | p+1,b => fun A => ∃ (Q : Batch) (q : ℕ), Q.card+q ≤ b ∧ ∀ ans, Play p q (Slice A Q ans)

def Maps (A B : Fam) (e : Adr → Adr) (K : Lab) :=
  ∀ N R, A N R → ∃ S, B (K ∪ e '' N) S ∧ e '' R ⊆ S

noncomputable def pull (Q : Batch) (e : Adr → Adr) (inj : Function.Injective e) :=
  Q.preimage e inj.injOn
@[simp] theorem in_pull {Q : Batch} {e : Adr → Adr} {inj : Function.Injective e} {x : Adr} :
    x ∈ pull Q e inj ↔ e x ∈ Q := Finset.mem_preimage

variable {e : Adr → Adr} {K : Lab} {A B : Fam} {p b q k n : ℕ}

theorem sub (Q : Batch) (inj : Function.Injective e) :
    (pull Q e inj).image e ⊆ Q := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact in_pull.mp hy

theorem cost (Q : Batch) (inj : Function.Injective e) :
    (pull Q e inj).card ≤ Q.card := by
  have h := Finset.card_le_card (sub Q inj)
  rwa [Finset.card_image_of_injective _ inj] at h

theorem sliced (m : Maps A B e K) (Q : Batch) (inj : Function.Injective e) (ans : Lab) :
    Maps (Slice A (pull Q e inj) ans) (Slice B Q (K ∪ e '' ans)) e K := by
  rintro N R ⟨ag,R0,orig,rfl⟩
  obtain ⟨S,big,inc⟩ := m _ _ orig
  refine ⟨S \ (Q : Lab),⟨?_,S,big,rfl⟩,?_⟩
  · intro x hx
    simp only [Set.mem_union,Set.mem_image]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,(ag y (in_pull.mpr hx)).mp hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,(ag y (in_pull.mpr hx)).mpr hy,rfl⟩
  · rintro _ ⟨y,⟨hy,hn⟩,rfl⟩
    exact ⟨inc ⟨y,hy,rfl⟩,fun w => hn (in_pull.mpr w)⟩

theorem project (m : Maps A B e K) (inj : Function.Injective e)
    (win : Play p b B) : Play p b A := by
  induction p generalizing b A B with
  | zero =>
    intro N R ha x hx
    obtain ⟨S,hS,h⟩ := m N R ha
    exact win _ _ hS (e x) (h ⟨x,hx,rfl⟩)
  | succ p ih =>
    obtain ⟨Q,q,hq,go⟩ := win
    refine ⟨pull Q e inj,q,Nat.le_trans (Nat.add_le_add_right (cost Q inj) _) hq,?_⟩
    exact fun ans => ih (sliced m Q inj ans) (go _)

theorem subsetY (N R : Lab) : pre true '' R ⊆ reqY N R := by
  unfold reqY
  split
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

theorem mapY (k n : ℕ) : Maps (Word (k+1) n) (Word (k+1) (n+1)) (pre true) ∅ := by
  intro N R h
  rw [Set.empty_union]
  exact ⟨_,Word.yes h,subsetY _ _⟩

theorem mapN (k n : ℕ) : Maps (Word (k+1) n) (Word (k+2) (n+1)) (pre false) {[]} := by
  intro N R h
  rw [Set.singleton_union]
  exact ⟨_,Word.no h,Set.Subset.rfl⟩

theorem positive (k n : ℕ) : ∃ R, Word k n ∅ R ∧ (0<k → 0<n → [] ∈ R) := by
  induction n with
  | zero => exact ⟨_,Word.leaf _,by simp⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨_,Word.none _,by simp⟩
    | succ k =>
      obtain ⟨R,h,_⟩ := ih
      have w := Word.yes h
      rw [Set.image_empty] at w
      exact ⟨_,w,by simp [reqY]⟩

def mask (Q : Batch) : Mask := fun x => decide (x ∈ Q)
noncomputable def descend (Q : Batch) (b : Bool) := pull Q (pre b) (one b)
@[simp] theorem maskSide (Q : Batch) (b : Bool) :
    mask (descend Q b) = side (mask Q) b := by
  funext x
  simp [mask,descend,pre,side]

theorem splitCost (Q : Batch) :
    (if mask Q [] then 1 else 0) + (descend Q true).card + (descend Q false).card ≤ Q.card := by
  let X := (descend Q true).image (pre true)
  let Y := (descend Q false).image (pre false)
  have dx : X ⊆ Q := sub Q (one _)
  have dy : Y ⊆ Q := sub Q (one _)
  have dis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hz h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp h
    cases e
  have size : (X ∪ Y).card = (descend Q true).card + (descend Q false).card := by
    rw [Finset.card_union_of_disjoint dis]
    exact congrArg₂ Nat.add (Finset.card_image_of_injective _ (one true))
      (Finset.card_image_of_injective _ (one false))
  have le := Finset.union_subset dx dy
  split
  · rename_i h
    have m : [] ∈ Q := by simpa [mask] using h
    have ne : [] ∉ X ∪ Y := by simp [X,Y,pre]
    have f := Finset.card_le_card (Finset.insert_subset m le)
    rw [Finset.card_insert_of_notMem ne] at f
    omega
  · have := Finset.card_le_card le
    omega

theorem totalPaid (k n : ℕ) (Q : Batch) : paid k n (mask Q) ≤ Q.card := by
  induction n generalizing k Q with
  | zero => simp [paid]
  | succ n ih =>
    cases k with
    | zero => simp [paid]
    | succ k =>
      have l := ih (k+1) (descend Q true)
      have r := ih k (descend Q false)
      rw [maskSide] at l r
      rw [paid]
      have := splitCost Q
      omega

end Screening.Suffix
