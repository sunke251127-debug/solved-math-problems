import Ascent.BlockShapes

namespace Ascent.BlockInsertion

private theorem split_at_zero_unique {P Q R S : List Nat} (hP : 0 ∉ P) (hR : 0 ∉ R)
    (he : P ++ 0::Q = R ++ 0::S) : P = R ∧ Q = S := by
  induction P generalizing R with
  | nil =>
    cases R with
    | nil => simpa using he
    | cons b R =>
      have h := List.cons.inj he
      exact False.elim (hR (by simp [h.1]))
  | cons a P ih =>
    cases R with
    | nil =>
      have h := List.cons.inj he
      exact False.elim (hP (by simp [h.1]))
    | cons b R =>
      obtain ⟨rfl,hr⟩ := List.cons.inj he
      obtain ⟨h₁,h₂⟩ := ih (fun hp => hP (List.mem_cons_of_mem _ hp))
        (fun hp => hR (List.mem_cons_of_mem _ hp)) hr
      exact ⟨by rw [h₁],h₂⟩

theorem Mark.child_eq_cut (g : Mark) : g.child =
    (g.left++[g.pivot]).map Nat.succ ++ 0::g.rawRight.map Nat.succ := by simp [Mark.child]

/-- The child determines both the parent and the selected marked slot. -/
theorem Mark.eq_of_child_eq {g h : Mark} (hg : g.noEqualNext) (hh : h.noEqualNext)
    (he : g.child = h.child) : g = h := by
  rw [g.child_eq_cut,h.child_eq_cut] at he
  obtain ⟨hp,hq⟩ := split_at_zero_unique (by simp) (by simp) he
  have inj := List.map_injective_iff.mpr Nat.succ_injective
  obtain ⟨hl,ha⟩ := List.append_inj' (inj hp) (by simp)
  have hr := inj hq
  cases g with
  | mk l a r dup =>
    cases h with
    | mk l' a' r' dup' =>
      simp only [List.cons.injEq, and_true] at ha
      change l = l' at hl
      change a = a' at ha
      subst l' a'
      cases dup <;> cases dup' <;> simp [Mark.rawRight] at hr
      · simp [hr]
      · subst r
        simp [Mark.noEqualNext] at hg
      · subst r'
        simp [Mark.noEqualNext] at hh
      · simp [hr]

private theorem double_regular (l : List Nat) (a : Nat) (r : List Nat)
    (hc : (Mark.mk l a r true).child.IsChain (· ≠ ·)) :
    (Mark.mk l a r true).noEqualNext := by
  cases r with
  | nil => simp [Mark.noEqualNext]
  | cons x s =>
    have ht := (List.isChain_append_cons_cons.mp hc).2.2
    change (0::a.succ::x.succ::s.map Nat.succ).IsChain (· ≠ ·) at ht
    have hn := (List.isChain_cons_cons.mp ht.tail).1
    simpa [Mark.noEqualNext,ne_comm] using hn

private theorem exists_map_succ {P : List Nat} (hP : 0 ∉ P) :
    ∃ v : List Nat, v.map Nat.succ = P :=
  (exists_map_iff P).mpr (fun x hx => by
    cases x with
    | zero => exact False.elim (hP hx)
    | succ x => exact ⟨x,rfl⟩)

/-- Delete the unique minimum and merge the two newly adjacent letters exactly when equal. -/
theorem exists_mark {d : Nat} {w : List Nat} (h : IsBlockShape (d+1) w) :
    ∃ g : Mark, IsBlockShape d g.parent ∧ g.child = w := by
  obtain ⟨P,Q,he,hp⟩ := List.eq_append_cons_of_mem ((h.support 0).mpr (Nat.zero_le _))
  have count := count_zero_le_one h.compact h.avoids
  rw [he,List.count_append] at count
  simp only [List.count_cons_self] at count
  have hq : 0 ∉ Q := List.count_eq_zero.mp (by omega)
  obtain ⟨L,hL⟩ := exists_map_succ hp
  obtain ⟨R,hR⟩ := exists_map_succ hq
  have hLne : L ≠ [] := by
    intro e
    have hhead := h.head
    simp [he,← hL,e] at hhead
  obtain ⟨l,a,hl⟩ := (List.eq_nil_or_concat' L).resolve_left hLne
  rw [← hL,← hR,hl] at he
  have make (g : Mark) (hg : g.noEqualNext) (he' : g.child = w) :
      ∃ g : Mark, IsBlockShape d g.parent ∧ g.child = w :=
    ⟨g,(g.child_shape_iff hg).mp (he' ▸ h),he'⟩
  cases R with
  | nil =>
    apply make ⟨l,a,[],false⟩ (by simp [Mark.noEqualNext])
    simpa [Mark.child,Mark.rawRight] using he.symm
  | cons x r =>
    by_cases hax : x = a
    · subst x
      have hc : (Mark.mk l a r true).child = w := by simpa [Mark.child,Mark.rawRight] using he.symm
      exact make _ (double_regular _ _ _ (hc ▸ h.compact)) hc
    · apply make ⟨l,a,x::r,false⟩
      · simp [Mark.noEqualNext,hax]
      · simpa [Mark.child,Mark.rawRight] using he.symm

/-- The minimum-insertion correspondence, with no overcount at any alphabet size. -/
theorem child_shape_unique {d : Nat} (w : List Nat) :
    IsBlockShape (d+1) w ↔ ∃! g : Mark, IsBlockShape d g.parent ∧ g.child = w := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := exists_mark h
    exact ⟨g,⟨hg,he⟩,fun h' hh => Mark.eq_of_child_eq
      (h'.parent_noEqualNext hh.1.compact) (g.parent_noEqualNext hg.compact) (hh.2.trans he.symm)⟩
  · rintro ⟨g,⟨hg,rfl⟩,_⟩
    exact g.child_shape hg

end Ascent.BlockInsertion
