import TreePrice
import TreeCount
import Mathlib.Data.Finset.Union

namespace Screening.TreeTests
open Finset
open scoped Classical

theorem union_limit {X Y : Type} [DecidableEq Y] (B : Finset X) (f : X → Finset Y)
    (u : ℕ) (g : ∀ x ∈ B, (f x).card ≤ u) : (B.biUnion f).card ≤ B.card*u := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    rw [biUnion_insert,card_insert_of_notMem hx,Nat.succ_mul]
    have v := g x (mem_insert_self _ _)
    have p := ih fun i hi => g i (mem_insert_of_mem hi)
    exact (card_union_le _ _).trans (by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Finset (Test ι)} {w : ℕ}

noncomputable def positives (D : Test ι) := (univ : Finset (State ι)).filter (hit D)

theorem relative_lower {U : Finset (ι → Bool)} {n : ℕ}
    (ok : knows A U) (size : U.card=2^n) (wm : w ≤ n)
    (b : legal A (2*Fintype.card ι+2+w)) :
    n+2^(n-w) ≤ A.card := by
  let B := A.filter detects
  let S := B.biUnion positives
  have sub : B ⊆ A := filter_subset _ _
  have d : ∀ D ∈ B, detects D := fun D h => (mem_filter.mp h).2
  have bound : S.card ≤ B.card*2^w := by
    apply union_limit
    intro D hd
    exact sensitive_mass (d D hd) (b D (sub hd)) _ (fun _ h => (mem_filter.mp h).2)
  have cov : U ⊆ S.image Prod.fst := by
    intro x hx
    obtain ⟨D,hd,e,a,v⟩ := needs_flip ok x hx
    exact mem_image.mpr ⟨(x,a),mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨hd,e⟩,mem_filter.mpr ⟨mem_univ _,v⟩⟩,rfl⟩
  have h := (card_le_card cov).trans card_image_le
  rw [size] at h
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
  have g : domain.card=2^(n+1) := by
    unfold domain
    rw [card_product,size,card_univ,Fintype.card_bool,Nat.pow_succ]
  exact width_lower wm (card_le_card sub) (h.trans bound)
    (by omega) (polarity_bound ok size sub d)

theorem knows_all (ok : learns A) : knows A univ :=
  fun x y _ _ => ok x y

theorem single_lower (ok : learns A) (wm : w ≤ Fintype.card ι)
    (b : legal A (2*Fintype.card ι+2+w)) :
    Fintype.card ι+2^(Fintype.card ι-w) ≤ A.card :=
  relative_lower (knows_all ok) (by rw [card_univ,Fintype.card_fun,Fintype.card_bool]) wm b

theorem too_small {b : ℕ} (h : legal A b) (low : b < 2*Fintype.card ι+2) :
    ¬learns A := by
  intro ok
  obtain ⟨D,hd,e,_⟩ := needs_flip (knows_all ok) (fun _ => false) (mem_univ _)
  have g := (cap_floor e).trans (h D hd)
  omega

end Screening.TreeTests
