import Ascent.Width
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace Ascent.RunCode

/-- All possible labels during the next `L` positions. -/
def pool (p : List Nat) (L : Nat) : Finset Nat :=
  choices p ∪ Finset.Ioc (cap p) (cap p + L)

theorem pool_card (p : List Nat) (L : Nat) :
    (pool p L).card ≤ (choices p).card + L := by
  simpa [pool] using Finset.card_union_le (choices p) (Finset.Ioc (cap p) (cap p + L))

theorem pool_mono (p : List Nat) {i j : Nat} (h : i ≤ j) : pool p i ⊆ pool p j := by
  intro x hx
  rcases Finset.mem_union.mp hx with hc | hi
  · exact Finset.mem_union_left _ hc
  · obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨h₁,by omega⟩)

/-- The bound applies to every label inside the continuation, including repeated labels. -/
theorem labels_subset_pool (p q : List Nat) (hw : AscentWord (p++q)) (ha : Avoids (p++q)) :
    q.toFinset ⊆ pool p q.length := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q x ih =>
    rw [← List.append_assoc] at hw ha
    obtain ⟨hp,hc⟩ := (ascentWord_snoc_iff _ _).mp hw
    have hav := (avoids_snoc_iff.mp ha).1
    have hx := (mem_choices_iff hav).mpr ⟨hc, ha⟩
    have hxpool : x ∈ pool p q.length := choices_append_subset p q hx
    have hm : pool p q.length ⊆ pool p (q++[x]).length := pool_mono p (by simp)
    intro y hy
    have hy' : y ∈ q ∨ y = x := by simpa [or_comm] using hy
    rcases hy' with h | rfl
    · exact hm (ih hp hav (List.mem_toFinset.mpr h))
    · exact hm hxpool

def newLabels (p q : List Nat) : Finset Nat := q.toFinset \ p.toFinset

theorem new_subset_pool (p q : List Nat) (hw : AscentWord (p++q)) (ha : Avoids (p++q)) :
    newLabels p q ⊆ pool p q.length := by
  intro x hx
  exact labels_subset_pool p q hw ha (Finset.mem_sdiff.mp hx).1

/-- Within an increasing run, sorting its new-label set recovers the new letters in order. -/
theorem sort_newLabels {p q : List Nat} (hq : q.Pairwise (· < ·)) :
    (newLabels p q).sort = q.filter (fun x => x ∉ p) := by
  let u := q.filter (fun x => x ∉ p)
  have he : newLabels p q = u.toFinset := by ext x; simp [newLabels,u]
  have hu : u.Pairwise (· < ·) := hq.filter _
  have hn : u.Nodup := hu.imp fun h => Nat.ne_of_lt h
  rw [he]
  exact (List.toFinset_sort (r := (· ≤ ·)) hn).mpr (hu.imp Nat.le_of_lt)

/-- The decoder may use all previously recovered letters, along with fixed side information
    such as the repeat flags. Only the new-label subset is chosen at this run. -/
structure Plan where
  len : Nat
  newCount : Nat
  decode : List Nat → Finset Nat → List Nat

inductive Fits (B : Nat) : List Plan → List Nat → List Nat → Prop
  | nil (p : List Nat) : Fits B [] p p
  | step {r : Plan} {rest : List Plan} {p q w : List Nat}
      (width : (choices p).card ≤ B) (length_eq : q.length = r.len)
      (word : AscentWord (p++q)) (avoid : Avoids (p++q))
      (num : (newLabels p q).card = r.newCount)
      (dec : r.decode p (newLabels p q) = q)
      (tail : Fits B rest (p++q) w) : Fits B (r::rest) p w

/-- The overcount enumerates subsets independently at each prefix. -/
def candidates (B : Nat) : List Plan → List Nat → Finset (List Nat)
  | [], p => {p}
  | r :: rest, p => if (choices p).card ≤ B then
      ((pool p r.len).powersetCard r.newCount).biUnion
        (fun s => candidates B rest (p ++ r.decode p s)) else ∅

theorem Fits.mem_candidates {B : Nat} {rs : List Plan} {p w : List Nat} (h : Fits B rs p w) :
    w ∈ candidates B rs p := by
  induction h with
  | nil p => simp [candidates]
  | @step r rs p q w width len word avoid num dec tail ih =>
    rw [candidates, if_pos width]
    apply Finset.mem_biUnion.mpr
    exact ⟨newLabels p q, Finset.mem_powersetCard.mpr
      ⟨len ▸ new_subset_pool p q word avoid,num⟩, by simpa [dec] using ih⟩

def productBound (B : Nat) (rs : List Plan) : Nat :=
  (rs.map fun r => (B + r.len).choose r.newCount).prod

theorem card_candidates (B : Nat) (rs : List Plan) (p : List Nat) :
    (candidates B rs p).card ≤ productBound B rs := by
  induction rs generalizing p with
  | nil => simp [candidates,productBound]
  | cons r rest ih =>
    simp only [candidates]
    split
    · rename_i hw
      let S := (pool p r.len).powersetCard r.newCount
      have hsize : S.card ≤ (B + r.len).choose r.newCount := by
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose _ ((pool_card _ _).trans (Nat.add_le_add_right hw _))
      calc
        _ ≤ ∑ s ∈ S, (candidates B rest (p ++ r.decode p s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, productBound B rest := Finset.sum_le_sum fun s _ => ih _
        _ = S.card * productBound B rest := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hsize
    · simp

theorem card_family_le_product {B : Nat} {rs : List Plan} {p : List Nat}
    (family : Finset (List Nat)) (h : ∀ w ∈ family, Fits B rs p w) :
    family.card ≤ productBound B rs :=
  (Finset.card_le_card (fun w hw => (h w hw).mem_candidates)).trans (card_candidates B rs p)

private theorem choose_mul_le (a b i j : Nat) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  induction a generalizing i with
  | zero => cases i <;> simp
  | succ a ih =>
    cases i with
    | zero =>
      simpa using Nat.choose_le_choose j (show b ≤ a+1+b by omega)
    | succ i =>
      have h₁ := ih i
      have h₂ := ih (i+1)
      rw [Nat.choose_succ_succ,Nat.add_mul]
      rw [show a+1+b = (a+b)+1 by omega, show i+1+j = (i+j)+1 by omega,
        Nat.choose_succ_succ]
      rw [show i+1+j = (i+j)+1 by omega] at h₂
      simp only [Nat.succ_eq_add_one]
      omega

theorem product_le_choose (B : Nat) (rs : List Plan) :
    productBound B rs ≤ (B * rs.length + (rs.map Plan.len).sum).choose
      (rs.map Plan.newCount).sum := by
  induction rs with
  | nil => simp [productBound]
  | cons r rest ih =>
    have h := (Nat.mul_le_mul_left ((B+r.len).choose r.newCount) ih).trans
      (choose_mul_le (B+r.len) (B * rest.length + (rest.map Plan.len).sum) r.newCount
        (rest.map Plan.newCount).sum)
    simpa [productBound,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem card_family_le_choose {B : Nat} {rs : List Plan} {p : List Nat}
    (family : Finset (List Nat)) (h : ∀ w ∈ family, Fits B rs p w) :
    family.card ≤ (B * rs.length + (rs.map Plan.len).sum).choose
      (rs.map Plan.newCount).sum :=
  (card_family_le_product family h).trans (product_le_choose B rs)

end Ascent.RunCode
