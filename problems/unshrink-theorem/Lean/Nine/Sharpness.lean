import Nine.Basic
import Mathlib.Data.List.Nodup

namespace Nine

private def minimumTerms (s : Nat) : Nat :=
  if s = 77 then 3 else if s = 114 then 4 else 0

private theorem sum_parity (g : List Nat) (h : ∀ x ∈ g, x % 2 = 1) :
    g.sum % 2 = g.length % 2 := by
  induction g with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem group_minimum (g : List Nat) (hd : g.Nodup)
    (hm : ∀ x ∈ g, x ≤ 57 ∧ x % 2 = 1) : minimumTerms g.sum ≤ g.length := by
  have hp := sum_parity g (fun x hx => (hm x hx).2)
  by_cases h : g.sum = 77
  · simp only [minimumTerms, h, if_true]
    by_contra! hshort
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show g.length = 1 by omega)
    have ha := (hm a (by simp)).1
    simp at h
    omega
  · by_cases h' : g.sum = 114
    · simp [minimumTerms, h']
      by_contra! hshort
      have hpos : 0 < g.length := by
        cases g with
        | nil => simp at h'
        | cons x xs => simp
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (show g.length = 2 by omega)
      have ha := (hm a (by simp)).1
      have hb := (hm b (by simp)).1
      have hab : a ≠ b := by simpa using hd
      simp at h'
      omega
    · simp [minimumTerms, h, h']

private theorem total_minimum (gs : List (List Nat))
    (h : ∀ g ∈ gs, minimumTerms g.sum ≤ g.length) :
    ((gs.map List.sum).map minimumTerms).sum ≤ gs.flatten.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have head := h g (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simpa only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      using Nat.add_le_add head tail

/-- Five targets 77 and four targets 114 require at least 31 distinct odd weights. -/
theorem not_partition_77 :
    ¬ Partition (odds 29) [77,77,77,77,77,114,114,114,114] := by
  rintro ⟨gs, hp, hs⟩
  have hodd : (odds 29).all (fun x => decide (x ≤ 57 ∧ x % 2 = 1)) = true := by decide
  have hd := hp.nodup_iff.mpr (show (odds 29).Nodup by decide)
  have hmin := total_minimum gs (fun g hg =>
    group_minimum g ((List.nodup_flatten.mp hd).1 g hg) (fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp hodd x
        (hp.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, hx⟩)))))
  rw [hs, hp.length_eq] at hmin
  exact (by decide : ¬ (([77,77,77,77,77,114,114,114,114].map minimumTerms).sum
    ≤ (odds 29).length)) hmin

/-- Every universal lower bound on the targets must be at least 78. -/
theorem threshold_lower_bound (L : Nat)
    (h : ∀ (m : Nat) (ts : List Nat), ts.length = 9 →
      (∀ a ∈ ts, L ≤ a) → ts.sum = m*m → Partition (odds m) ts) :
    78 ≤ L := by
  by_contra! hsmall
  apply not_partition_77
  apply h 29 _ (by decide) _ (by decide)
  intro a ha
  simp at ha
  omega

end Nine
