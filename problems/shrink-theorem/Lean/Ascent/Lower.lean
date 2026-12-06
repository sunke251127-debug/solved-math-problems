import Ascent.Structure
import Ascent.Words
import Ascent.Count
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Ascent
namespace Lower

/-- The alternating prefix with exactly `r` ascents. -/
def seed : Nat → List Nat
  | 0 => []
  | r + 1 => seed r ++ [0, 1]

private theorem seed_length (r : Nat) : (seed r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [seed, ih, Nat.mul_succ]

private theorem seed_binary {r x : Nat} (hx : x ∈ seed r) : x ≤ 1 := by
  induction r with
  | zero => simp [seed] at hx
  | succ r ih =>
    simp [seed] at hx
    rcases hx with h | h | h
    · exact ih h
    · omega
    · omega

private theorem seed_avoids (r : Nat) : Avoids (seed r) := by
  intro a b c hab hbc
  constructor <;> intro h <;> have hc := seed_binary (h.mem (show c ∈ _ by simp)) <;> omega

private theorem cap_snoc {w : List Nat} (hw : w ≠ []) (x : Nat) :
    cap (w ++ [x]) = cap w + (if w.getLastD 0 < x then 1 else 0) := by
  simp [cap, hw, ascents_append_singleton w x hw, Nat.add_right_comm]

private theorem cap_snoc_mono {w : List Nat} (hw : w ≠ []) (x : Nat) :
    cap w ≤ cap (w ++ [x]) := by rw [cap_snoc hw]; omega

private theorem seed_valid (r : Nat) : AscentWord (seed r) ∧ ascents (seed r) = r := by
  induction r with
  | zero => exact ⟨.nil, rfl⟩
  | succ r ih =>
    have hz : AscentWord (seed r ++ [0]) := .snoc ih.1 (Nat.zero_le _)
    have hc : 1 ≤ cap (seed r ++ [0]) := by simp [cap]
    have ha : ascents (seed r ++ [0]) = r := by
      by_cases he : seed r = []
      · rw [he] at ih ⊢
        simpa [ascents, risesFrom] using ih.2
      · simp [ascents_append_singleton _ _ he, ih.2]
    have hn : seed r ++ [0] ≠ [] := by simp
    have hr := ascents_append_singleton (seed r ++ [0]) 1 hn
    refine ⟨by simpa [seed, List.append_assoc] using AscentWord.snoc hz hc, ?_⟩
    simpa [seed, List.append_assoc, ha] using hr

private theorem avoids_fresh {w : List Nat} {x : Nat} (hw : Avoids w) (hx : x ∉ w) :
    Avoids (w ++ [x]) := by
  apply avoids_snoc_iff.mpr
  refine ⟨hw, ?_⟩
  intro a b c _ _ h
  constructor <;> rintro rfl <;> exact hx (h.mem (by simp))

/-- A list of distinct fresh letters chosen under the original cap can all be appended. -/
private theorem extend_fresh {w u : List Nat} (hn : w ≠ []) (hw : AscentWord w)
    (ha : Avoids w) (hu : u.Nodup) (h : ∀ x ∈ u, x ≤ cap w ∧ x ∉ w) :
    AscentWord (w ++ u) ∧ Avoids (w ++ u) := by
  induction u generalizing w with
  | nil => simpa using And.intro hw ha
  | cons x xs ih =>
    obtain ⟨hcap,hfresh⟩ := h x (by simp)
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hu
    have hp := ih (w := w ++ [x]) (by simp) (.snoc hw hcap)
      (avoids_fresh ha hfresh) hxs (by
        intro y hy
        obtain ⟨hyc,hyw⟩ := h y (by simp [hy])
        exact ⟨hyc.trans (cap_snoc_mono hn x), by
          have hne : y ≠ x := fun e => hnot (e ▸ hy)
          simp [hyw,hne]⟩)
    simpa [List.append_assoc] using hp

private theorem cap_increasing {w u : List Nat} (hn : w ≠ []) (hu : u.Pairwise (· < ·))
    (h : ∀ x ∈ u, w.getLastD 0 < x) : cap w + u.length ≤ cap (w ++ u) := by
  induction u generalizing w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hlt,hxs⟩ := List.pairwise_cons.mp hu
    have hx := h x (by simp)
    have hi := ih (w := w ++ [x]) (by simp) hxs (by simpa using hlt)
    rw [cap_snoc hn, if_pos hx] at hi
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using hi

private theorem block_rises {w u : List Nat} (hn : w ≠ []) (hu : u.Pairwise (· < ·)) :
    cap w + (u.length - 1) ≤ cap (w ++ u) := by
  cases u with
  | nil => simp
  | cons x xs =>
    obtain ⟨hlt,hxs⟩ := List.pairwise_cons.mp hu
    have hi := cap_increasing (w := w ++ [x]) (by simp) hxs (by simpa using hlt)
    have hm := Nat.add_le_add_right (cap_snoc_mono hn x) xs.length
    simpa [List.append_assoc] using hm.trans hi

def fresh (w : List Nat) : Finset Nat := Finset.range (cap w + 1) \ w.toFinset

/-- Choose a fresh subset and append its increasing enumeration. -/
def children (k : Nat) (w : List Nat) : Finset (List Nat) :=
  ((fresh w).powersetCard k).image fun s => w ++ s.sort

def level (m k : Nat) : Nat → Finset (List Nat)
  | 0 => {seed (2*m)}
  | t + 1 => (level m k t).biUnion (children k)

private structure Ready (m k t : Nat) (w : List Nat) : Prop where
  len : w.length = 4*m + t*k
  word : AscentWord w
  avoid : Avoids w
  used : w.toFinset.card ≤ 2 + t*k
  room : 2*m + 1 + t*(k-1) ≤ cap w

private theorem ready_seed (m k : Nat) (hm : 0 < m) : Ready m k 0 (seed (2*m)) := by
  have hn : seed (2*m) ≠ [] := by
    intro he
    have hh := seed_length (2*m)
    rw [he] at hh
    simp at hh
    omega
  obtain ⟨hw,ha⟩ := seed_valid (2*m)
  refine ⟨by simp [seed_length]; omega, hw, seed_avoids _, ?_, ?_⟩
  · have hsub : (seed (2*m)).toFinset ⊆ Finset.range 2 := by
      intro x hx
      exact Finset.mem_range.mpr (by have := seed_binary (List.mem_toFinset.mp hx); omega)
    simpa using Finset.card_le_card hsub
  · simp [cap, hn, ha]

private theorem ready_step {m k t : Nat} (hm : 0 < m) {w v : List Nat}
    (h : Ready m k t w) (hv : v ∈ children k w) : Ready m k (t+1) v := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hn : w ≠ [] := by
    intro he
    have hlen := h.len
    rw [he] at hlen
    simp at hlen
    omega
  obtain ⟨hw,ha⟩ := extend_fresh (u := s.sort) hn h.word h.avoid (s.sort_nodup (· ≤ ·)) (by
    intro x hx
    have hxs : x ∈ s := by simpa using hx
    obtain ⟨hr, hf⟩ := Finset.mem_sdiff.mp (hsub hxs)
    exact ⟨by have := Finset.mem_range.mp hr; omega, by simpa using hf⟩)
  refine ⟨?_,hw,ha,?_,?_⟩
  · simp [h.len, hcard, Nat.succ_mul, Nat.add_assoc]
  · have he := Finset.card_union_le w.toFinset s
    simp only [List.toFinset_append, Finset.sort_toFinset]
    rw [hcard] at he
    have hu := h.used
    rw [Nat.succ_mul t k]
    omega
  · have hr := block_rises hn (s.sortedLT_sort.pairwise)
    simp only [Finset.length_sort,hcard] at hr
    have hb := h.room
    rw [Nat.succ_mul t (k-1)]
    omega

private theorem ready_level {m k t : Nat} (hm : 0 < m) {w : List Nat}
    (hw : w ∈ level m k t) : Ready m k t w := by
  induction t generalizing w with
  | zero =>
    have he : w = seed (2*m) := Finset.mem_singleton.mp hw
    subst w
    exact ready_seed m k hm
  | succ t ih =>
    obtain ⟨p,hp,hc⟩ := Finset.mem_biUnion.mp hw
    exact ready_step hm (ih hp) hc

private theorem fresh_card {m k t : Nat} {w : List Nat} (h : Ready m k t w)
    (hk : 0 < k) (ht : t ≤ m) : m ≤ (fresh w).card := by
  have hd := Finset.le_card_sdiff w.toFinset (Finset.range (cap w + 1))
  simp only [Finset.card_range] at hd
  change m ≤ (Finset.range (cap w + 1) \ w.toFinset).card
  have hh : t * (k-1) + t = t*k := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hu := h.used
  have hb := h.room
  omega

private theorem children_card (k : Nat) (w : List Nat) :
    (children k w).card = (fresh w).card.choose k := by
  unfold children
  rw [Finset.card_image_of_injective, Finset.card_powersetCard]
  intro s t he
  have hh : s.sort = t.sort := List.append_cancel_left he
  simpa using congrArg List.toFinset hh

private theorem children_disjoint {k : Nat} {w v : List Nat} (hl : w.length = v.length)
    (hne : w ≠ v) : Disjoint (children k w) (children k v) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp hz'
  exact hne (List.append_inj_left he.symm hl)

theorem level_card (m k t : Nat) (hm : 0 < m) (hk : 0 < k) (ht : t ≤ m) :
    (m.choose k)^t ≤ (level m k t).card := by
  induction t with
  | zero => simp [level]
  | succ t ih =>
    have htm : t ≤ m := by omega
    have hdis : (↑(level m k t) : Set (List Nat)).PairwiseDisjoint (children k) := by
      intro x hx y hy hxy
      exact children_disjoint ((ready_level hm hx).len.trans (ready_level hm hy).len.symm) hxy
    calc
      (m.choose k)^(t+1) = (m.choose k)^t * m.choose k := pow_succ _ _
      _ ≤ (level m k t).card * m.choose k := Nat.mul_le_mul_right _ (ih htm)
      _ = ∑ _w ∈ level m k t, m.choose k := by simp
      _ ≤ ∑ w ∈ level m k t, (children k w).card := by
        apply Finset.sum_le_sum
        intro w hw
        rw [children_card]
        exact Nat.choose_le_choose _ (fresh_card (ready_level hm hw) hk htm)
      _ = (level m k (t+1)).card := (Finset.card_biUnion hdis).symm

/-- The block choices inject into the actual avoidance class at the specified length. -/
theorem choose_pow_le_A (m k : Nat) (hk : 0 < k) (hkm : k ≤ m) :
    (m.choose k)^m ≤ A ((k+4)*m) := by
  have hm : 0 < m := by omega
  apply (level_card m k m hm hk (by omega)).trans
  apply Finset.card_le_card
  intro w hw
  have hr := ready_level hm hw
  apply mem_words_iff.mpr
  exact ⟨by rw [hr.len, Nat.add_mul, Nat.mul_comm m k, Nat.add_comm], hr.word, hr.avoid⟩

end Lower
end Ascent
