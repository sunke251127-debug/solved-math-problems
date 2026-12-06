import Nine.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

namespace Nine

/-- Reorder a list while prescribing the order of its image under a map. -/
theorem lift_map_perm {α β : Type*} {f : α → β} {xs ys : List β}
    (p : xs.Perm ys) (gs : List α) (h : gs.map f = xs) :
    ∃ hs, gs.Perm hs ∧ hs.map f = ys := by
  induction p generalizing gs with
  | nil => exact ⟨gs, .refl _, h⟩
  | cons v _ ih =>
    obtain _ | ⟨g, gs⟩ := gs
    · simp at h
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hs, hp, hm⟩ := ih gs h.2
    exact ⟨g :: hs, hp.cons _, by simp [h.1, hm]⟩
  | swap x y l =>
    obtain _ | ⟨g, gs⟩ := gs
    · simp at h
    obtain _ | ⟨u, gs⟩ := gs
    · simp at h
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨u :: g :: gs, .swap .., by simp [h.1, h.2.1, h.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨hs, hp, hm⟩ := ih₁ gs h
    obtain ⟨ks, kp, km⟩ := ih₂ hs hm
    exact ⟨ks, hp.trans kp, km⟩

/-- Permuting the targets reorders whole groups. -/
theorem partition_perm_targets {ws ts us : List Nat} (part : Partition ws ts)
    (p : ts.Perm us) : Partition ws us := by
  obtain ⟨gs, hg, hm⟩ := part
  obtain ⟨hs, hp, h⟩ := lift_map_perm p gs hm
  exact ⟨hs, hp.symm.flatten.trans hg, h⟩

private theorem lower_sum (l : Nat) (ts : List Nat) (h : ∀ a ∈ ts, l ≤ a) :
    l * ts.length ≤ ts.sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

private theorem upper_sum (u : Nat) (ts : List Nat) (h : ∀ a ∈ ts, a ≤ u) :
    ts.sum ≤ u * ts.length := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Each large target absorbs the largest remaining odd integer. Once this stops,
the finite statement applies to the sorted targets. -/
theorem universal_of_core (core : ∀ m, 27 ≤ m → m ≤ 36 → CoreCase m)
    (m : Nat) (ts : List Nat) (hlen : ts.length = 9)
    (hmin : ∀ a ∈ ts, 78 ≤ a) (hsum : ts.sum = m*m) : Partition (odds m) ts := by
  induction m using Nat.strong_induction_on generalizing ts with
  | h m ih =>
    have hlo := lower_sum 78 ts hmin
    rw [hlen, hsum] at hlo
    have h27 : 27 ≤ m := by
      by_contra! hn
      have ht := Nat.mul_le_mul (show m ≤ 26 by omega) (show m ≤ 26 by omega)
      omega
    by_cases bounded : ∀ a ∈ ts, a ≤ 2*m+76
    · have hup := upper_sum (2*m+76) ts bounded
      rw [hlen, hsum] at hup
      have h36 : m ≤ 36 := by
        by_contra! hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 37 ≤ m by omega)
        nlinarith [Nat.zero_le (d*d)]
      have p := List.mergeSort_perm ts (fun a b => decide (a ≤ b))
      apply partition_perm_targets _ p
      exact core m h27 h36 _ (p.length_eq.trans hlen)
        (List.pairwise_mergeSort' (· ≤ ·) ts)
        (fun a ha => ⟨hmin a (p.mem_iff.mp ha), bounded a (p.mem_iff.mp ha)⟩)
        (p.sum_eq.trans hsum)
    · push_neg at bounded
      obtain ⟨a, ha, hlarge⟩ := bounded
      cases m with
      | zero => omega
      | succ k =>
        have p := List.perm_cons_erase ha
        have hlen' := p.length_eq
        have hsum' := p.sum_eq
        simp only [List.length_cons] at hlen'
        simp only [List.sum_cons] at hsum'
        have hw : a - (2*k+1) + (2*k+1) = a := by omega
        have pt := ih k (by omega) ((a-(2*k+1)) :: ts.erase a)
          (by simpa only [List.length_cons] using hlen'.symm.trans hlen)
          (by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · omega
            · exact hmin b (List.mem_of_mem_erase hb))
          (by simp only [List.sum_cons]; nlinarith [hw])
        obtain ⟨gs, hp, hm⟩ := pt
        obtain _ | ⟨g, gs⟩ := gs
        · simp at hm
        simp only [List.map_cons, List.cons.injEq] at hm
        apply partition_perm_targets _ p.symm
        refine ⟨((2*k+1) :: g) :: gs, ?_, ?_⟩
        · exact hp.cons _
        · rw [List.map_cons, List.sum_cons, hm.1, hm.2, Nat.add_comm (2*k+1), hw]

end Nine
