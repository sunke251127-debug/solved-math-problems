import Ascent.CompactRecords
import Ascent.Compression
import Ascent.Continuations

namespace Ascent
namespace CompactRecords

/-- Number of continuations with a strict change at each adjacent position. -/
def afterCount (L : Nat) (p : List Nat) : Nat :=
  ((suffixes L p).filter (fun w => (p.getLastD 0 :: w).IsChain (· ≠ ·))).card

private theorem prefix_sum (k : Nat) (p : List Nat) (f : List Nat → Nat) :
    (∑ w ∈ suffixes (k+1) p, f w) =
      ∑ x ∈ choices p, ∑ s ∈ suffixes k (p++[x]), f (x::s) := by
  rw [suffixes,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨t,_,h⟩ := Finset.mem_image.mp h₂
    exact hxy (List.cons.inj h).1.symm

private theorem afterCount_succ (k : Nat) (p : List Nat) :
    afterCount (k+1) p = ∑ x ∈ choices p, if p.getLastD 0 = x then 0 else afterCount k (p++[x]) := by
  rw [afterCount,Finset.card_filter,prefix_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.getLastD 0 = x
  · have hh : p.getLast?.getD 0 = x := by simpa only [List.getLastD_eq_getLast?] using hx
    simp [hh,List.isChain_cons_cons]
  · have hh : p.getLast?.getD 0 ≠ x := by simpa only [List.getLastD_eq_getLast?] using hx
    simp [hh,List.isChain_cons_cons,afterCount]

private theorem from_zero (n : Nat) : Compression.compressedCount (n+1) = afterCount n [0] := by
  let S := (suffixes n [0]).filter (fun v => (0::v).IsChain (· ≠ ·))
  have h₀ : AscentWord [0] := .snoc .nil (by decide)
  have v₀ : Avoids [0] := avoids_of_binary (by simp)
  have he : ((words (n+1)).filter (fun w => w.IsChain (· ≠ ·))) = S.image (List.cons 0) := by
    ext w
    constructor
    · intro h
      obtain ⟨hw,hc⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,ha,hv⟩ := mem_words_iff.mp hw
      cases w with
      | nil => simp at hl
      | cons x s =>
        have hx := ((ascentWord_append_iff (p := [x]) (by simp) s).mp ha).1
        have hx0 := ((ascentWord_snoc_iff [] x).mp hx).2
        simp [cap] at hx0
        subst x
        exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨(mem_suffixes n [0] s h₀ v₀).mpr
          ⟨by simpa using hl,ha,hv⟩,hc⟩,rfl⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ht,hc⟩ := Finset.mem_filter.mp hs
      obtain ⟨hl,ha,hv⟩ := (mem_suffixes n [0] s h₀ v₀).mp ht
      exact Finset.mem_filter.mpr ⟨mem_words_iff.mpr ⟨by simp [hl],ha,hv⟩,hc⟩
  rw [Compression.compressedCount,he,Finset.card_image_of_injective _ (by
    intro x y h; exact (List.cons.inj h).2)]
  rfl

private theorem binary_choices {w : List Nat} (h : ∀ x ∈ w, x ≤ 1) :
    choices w = Finset.range (cap w + 1) := by
  have hz : blocked w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a,b,c,hab,hbc,hs,_⟩ := mem_blocked.mp hx
    have := h c (hs.subset (by simp))
    omega
  simp [choices,hz]

private theorem enter_record (k : Nat) (p : List Nat) (i : Nat)
    (ha : AscentWord (0::p)) (hb : ∀ x ∈ 0::p, x ≤ 1) (hi : i < ascents (0::p)) :
    afterCount k ((0::p) ++ [i+2]) = count k i (ascents (0::p)-i) := by
  let w := 0::p
  let M := i+2
  have hne : w ≠ [] := by simp [w]
  have hx : M ≤ cap w := by simp [M,w,cap]; omega
  have hW : AscentWord (w++[M]) := .snoc ha hx
  have hm : ∀ x ∈ w, x < M := fun x h => by have := hb x h; dsimp [M]; omega
  have hp : Avoids w := avoids_of_binary hb
  have hv : Avoids (w++[M]) := ((mem_choices_iff hp).mp (by
    rw [binary_choices hb]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx))).2
  have h1 : 1 ∈ p := by
    by_contra hn
    have H (u : List Nat) (h : ∀ x ∈ u, x = 0) : risesFrom 0 u = 0 := by
      induction u with
      | nil => rfl
      | cons x s ih =>
        have hx := h x (by simp)
        subst x
        simp [risesFrom,ih (fun y hy => h y (by simp [hy]))]
    have hzero : ascents (0::p) = 0 := H p (fun x h => by
      have := hb x (by simp [h])
      have hne' : x ≠ 1 := fun he => hn (he ▸ h)
      omega)
    omega
  have hl := hm (w.getLastD 0) (by simp [w,List.getLastD])
  have hcap : cap (w++[M]) = M+(ascents w-i) := by
    simp only [cap,List.append_eq_nil_iff,List.cons_ne_nil,and_false,if_false,
      ascents_append_singleton _ _ hne,if_pos hl]
    dsimp [M,w]; omega
  have hS : smallerAvailable M w.toFinset = Finset.Ico 2 M := by
    ext x
    simp only [smallerAvailable,Finset.mem_sdiff,Finset.mem_Ico,List.mem_toFinset]
    exact ⟨And.left,fun h => ⟨h,fun hx => by have := hb x hx; omega⟩⟩
  have hsize : (smallerAvailable M w.toFinset).card = i := by rw [hS,Nat.card_Ico]; dsimp [M]; omega
  have H := actual_count h1 hm hp hW hcap k
  change _ = count k (smallerAvailable M w.toFinset).card (ascents w-i) at H
  rw [hsize] at H
  let S := (suffixes k (w++[M])).filter (fun s => (M::s).IsChain (· ≠ ·))
  let E : {s : List Nat // (AscentWord (w ++ M::s) ∧ Avoids (w ++ M::s)) ∧ s.length = k ∧
      (M::s).IsChain (· ≠ ·)} ≃ ↥S := Equiv.subtypeEquivRight (fun s => by
    simp only [S,Finset.mem_filter,mem_suffixes _ _ _ hW hv,List.append_assoc,List.singleton_append]
    tauto)
  rw [Nat.card_congr E] at H
  have hcard : Nat.card ↥S = S.card := by simp
  rw [hcard] at H
  change afterCount k (w++[M]) = _
  have hlast : (w++[M]).getLastD 0 = M := by simp
  rw [afterCount,hlast]
  exact H

/-- At an alternating binary prefix there is exactly one binary continuation.
    The other possible next letters initiate a record block. -/
private theorem binary_step (k h : Nat) (p : List Nat) (ha : AscentWord (0::p))
    (hb : ∀ x ∈ 0::p, x ≤ 1) (hl : (0::p).getLastD 0 = h%2)
    (hr : ascents (0::p) = (h+1)/2) :
    afterCount (k+1) (0::p) =
      afterCount k ((0::p)++[(h+1)%2]) +
      ∑ i ∈ Finset.range ((h+1)/2), count k i ((h+1)/2-i) := by
  have hw : choices (0::p) = Finset.range (2+(h+1)/2) := by
    rw [binary_choices hb,cap,if_neg (List.cons_ne_nil _ _),hr]
    congr 1; omega
  rw [afterCount_succ,hw,Finset.sum_range_add]
  have he : (∑ i ∈ Finset.range ((h+1)/2),
      if (0::p).getLastD 0 = 2+i then 0 else afterCount k ((0::p)++[2+i])) =
      ∑ i ∈ Finset.range ((h+1)/2), count k i ((h+1)/2-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < ascents (0::p) := by rw [hr]; exact Finset.mem_range.mp hi
    have hn : (0::p).getLastD 0 ≠ 2+i := by omega
    rw [if_neg hn]
    simpa only [hr,Nat.add_comm i 2] using enter_record k p i ha hb him
  rw [he]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,hl]
  rcases (show h%2 = 0 ∨ h%2 = 1 by omega) with hz|hz
  · have hn : (h+1)%2=1 := by omega
    simp [hz,hn]
  · have hn : (h+1)%2=0 := by omega
    simp [hz,hn]

private theorem alternating_prefix (n h : Nat) (p : List Nat) (ha : AscentWord (0::p))
    (hb : ∀ x ∈ 0::p, x ≤ 1) (hl : (0::p).getLastD 0 = h%2)
    (hr : ascents (0::p) = (h+1)/2) :
    afterCount n (0::p) = 1 + ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range ((h+j+1)/2),
      count (n-j-1) i ((h+j+1)/2-i) := by
  induction n generalizing h p with
  | zero =>
    have he : (({[]} : Finset (List Nat)).filter (fun v =>
        ((0::p).getLastD 0 :: v).IsChain (· ≠ ·))) = {[]} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,by simp⟩
    simp only [afterCount,suffixes,he,Finset.card_singleton,Finset.sum_range_zero,Nat.add_zero]
  | succ n ih =>
    let x := (h+1)%2
    let w := 0::p
    have hx : x ≤ 1 := by dsimp [x]; omega
    have ha' : AscentWord (w++[x]) := .snoc ha (by simp [cap,w]; omega)
    have hb' : ∀ y ∈ w++[x], y ≤ 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact hb y hy
      · simpa [List.mem_singleton.mp hy] using hx
    have hl' : (w++[x]).getLastD 0 = (h+1)%2 := by simp [x]
    have hr' : ascents (w++[x]) = (h+1+1)/2 := by
      rw [ascents_append_singleton _ _ (by simp [w])]
      dsimp [w,x]
      rw [hl,hr]
      split <;> omega
    have H := ih (h+1) (p++[x]) ha' hb' hl' hr'
    rw [binary_step n h p ha hb hl hr]
    change afterCount n (0::(p++[x])) + _ = _
    rw [H,Finset.sum_range_succ' (f := fun j => ∑ i ∈ Finset.range ((h+j+1)/2),
      count (n+1-j-1) i ((h+j+1)/2-i))]
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel]
    have hs (j : Nat) : h+1+j+1 = h+(j+1)+1 := by omega
    have ht (j : Nat) : n+1-(j+1)-1 = n-j-1 := by omega
    simp_rw [hs,ht]
    ac_rfl

/-- All compressed lengths. Prefix length h+1 has (h+1)/2 ascents; the two lengths
    giving r ascents are 2r and 2r+1, which yield the multiplier X^(2r)(1+X). -/
theorem compressed_by_records (n : Nat) :
    Compression.compressedCount (n+1) = 1 + ∑ h ∈ Finset.range n,
      ∑ i ∈ Finset.range ((h+1)/2), count (n-h-1) i ((h+1)/2-i) := by
  rw [from_zero]
  simpa using alternating_prefix n 0 [] (.snoc .nil (by decide)) (by simp) (by decide) (by decide)

theorem binary_prefix_lengths (h r : Nat) :
    (h+1)/2 = r ↔ h+1 = 2*r ∨ h+1 = 2*r+1 := by omega

/-- The original all-length sequence expressed solely through its compressed record counts. -/
theorem all_counts (n : Nat) :
    A (n+1) = ∑ m ∈ Finset.range (n+1), n.choose m *
      (1 + ∑ h ∈ Finset.range m, ∑ i ∈ Finset.range ((h+1)/2),
        count (m-h-1) i ((h+1)/2-i)) := by
  rw [Compression.count_binomial]
  simp_rw [compressed_by_records]

end CompactRecords
end Ascent
