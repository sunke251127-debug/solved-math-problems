import Std

namespace Ascent

/-- The two forbidden subsequences in the original question. -/
def Avoids (w : List Nat) : Prop :=
  ∀ a b c : Nat, a < b → b < c →
    ¬ [a,b,c,a].Sublist w ∧ ¬ [a,b,c,b].Sublist w

/-- The forbidden three-term subsequence used inside record blocks. -/
def AvoidsABA (w : List Nat) : Prop :=
  ∀ a c : Nat, a < c → ¬ [a,c,a].Sublist w

theorem Avoids.sublist {p w : List Nat} (h : Avoids w) (s : p.Sublist w) : Avoids p := by
  intro a b c hab hbc
  obtain ⟨h₁,h₂⟩ := h a b c hab hbc
  exact ⟨fun hs => h₁ (hs.trans s), fun hs => h₂ (hs.trans s)⟩

theorem AvoidsABA.sublist {p w : List Nat} (h : AvoidsABA w) (s : p.Sublist w) :
    AvoidsABA p := fun a c hac hs => h a c hac (hs.trans s)

/-- Given an extra letter on the right, a new occurrence must end there. -/
theorem sublist_snoc_iff {p w : List Nat} {a x : Nat} :
    (p ++ [a]).Sublist (w ++ [x]) ↔
      (p ++ [a]).Sublist w ∨ (a = x ∧ p.Sublist w) := by
  rw [← List.reverse_sublist]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rw [List.sublist_cons_iff]
  have hfirst : (a :: p.reverse).Sublist w.reverse ↔ (p ++ [a]).Sublist w := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] using (List.reverse_sublist (l₁ := p ++ [a]) (l₂ := w))
  simp [hfirst, and_assoc]

/-- A letter is legal exactly when no earlier increasing triple bans it. -/
theorem avoids_snoc_iff {w : List Nat} {x : Nat} :
    Avoids (w ++ [x]) ↔ Avoids w ∧
      ∀ a b c : Nat, a < b → b < c → [a,b,c].Sublist w → x ≠ a ∧ x ≠ b := by
  constructor
  · intro h
    refine ⟨h.sublist (List.sublist_append_left _ _), ?_⟩
    intro a b c hab hbc hs
    obtain ⟨h₁,h₂⟩ := h a b c hab hbc
    exact ⟨fun he => h₁ (sublist_snoc_iff.mpr (Or.inr ⟨he.symm,hs⟩)),
      fun he => h₂ (sublist_snoc_iff.mpr (Or.inr ⟨he.symm,hs⟩))⟩
  · rintro ⟨h,f⟩ a b c hab hbc
    obtain ⟨h₁,h₂⟩ := h a b c hab hbc
    constructor
    · intro hs
      rcases sublist_snoc_iff (p := [a,b,c]) |>.mp hs with hp | ⟨he,hp⟩
      · exact h₁ hp
      · exact (f a b c hab hbc hp).1 he.symm
    · intro hs
      rcases sublist_snoc_iff (p := [a,b,c]) |>.mp hs with hp | ⟨he,hp⟩
      · exact h₂ hp
      · exact (f a b c hab hbc hp).2 he.symm

/-- If the first required letter is absent on the left, the entire pattern is on the right. -/
private theorem skip_prefix {a : Nat} {w s : List Nat} (p : List Nat) (ha : a ∉ p)
    (h : (a::w).Sublist (p ++ s)) : (a::w).Sublist s := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    have hax : a ≠ x := fun he => ha (by simp [he])
    apply ih (fun hp => ha (List.mem_cons_of_mem _ hp))
    simpa [List.sublist_cons_iff, hax] using h

/-- An ABA witness crossing a concatenation uses its repeated value on both sides. -/
theorem aba_split {a c : Nat} {p s : List Nat} (h : [a,c,a].Sublist (p ++ s)) :
    [a,c,a].Sublist p ∨ [a,c,a].Sublist s ∨ (a ∈ p ∧ a ∈ s) := by
  by_cases hp : a ∈ p
  · by_cases hs : a ∈ s
    · exact Or.inr (Or.inr ⟨hp,hs⟩)
    · left
      have hr : [a,c,a].Sublist (s.reverse ++ p.reverse) := by
        simpa using (List.reverse_sublist.mpr h)
      have hr' := skip_prefix s.reverse (by simpa using hs) hr
      simpa using (List.reverse_sublist.mpr hr')
  · exact Or.inr (Or.inl (skip_prefix p hp h))

/-- A strict record separates the two ABA-avoiding words and seals every old label. -/
theorem avoidsABA_record_iff {p s : List Nat} {M : Nat} (hM : ∀ a ∈ p, a < M) :
    AvoidsABA (p ++ M::s) ↔
      AvoidsABA p ∧ AvoidsABA (M::s) ∧ ∀ a ∈ p, a ∉ s := by
  constructor
  · intro h
    refine ⟨h.sublist (List.sublist_append_left _ _),
      h.sublist (List.sublist_append_right _ _), ?_⟩
    intro a hp hs
    have hp' := List.singleton_sublist.mpr hp
    have hs' := (List.singleton_sublist.mpr hs).cons₂ M
    exact h a M (hM a hp) (hp'.append hs')
  · rintro ⟨hp,hs,hd⟩ a c hac h
    rcases aba_split h with u | v | ⟨ap,as⟩
    · exact hp a c hac u
    · exact hs a c hac v
    · rcases List.mem_cons.mp as with he | he
      · have := hM a ap
        omega
      · exact hd a ap he

theorem avoids_of_binary {w : List Nat} (hb : ∀ x ∈ w, x ≤ 1) : Avoids w := by
  intro a b c hab hbc
  constructor <;> intro h <;>
    have hc := hb c (h.subset (by simp)) <;> omega

/-- The full pattern condition at the first nonbinary value. -/
theorem avoids_first_record_iff {p s : List Nat} {M : Nat}
    (hb : ∀ x ∈ p, x ≤ 1) (h1 : 1 ∈ p) (hM : 1 < M) :
    Avoids ((0::p) ++ M::s) ↔ (∀ x ∈ s, 2 ≤ x) ∧ AvoidsABA (M::s) := by
  constructor
  · intro h
    have h01 := (List.singleton_sublist.mpr h1).cons₂ 0
    have h₁ := h 0 1 M (by decide) hM
    have large : ∀ x ∈ s, 2 ≤ x := by
      intro x hx
      have hs := h01.append ((List.singleton_sublist.mpr hx).cons₂ M)
      by_cases hx0 : x = 0
      · subst x
        exact False.elim (h₁.1 hs)
      by_cases hx1 : x = 1
      · subst x
        exact False.elim (h₁.2 hs)
      omega
    refine ⟨large, ?_⟩
    intro a c hac hp
    have ha := hp.subset (show a ∈ [a,c,a] by simp)
    have ha0 : 0 < a := by
      rcases List.mem_cons.mp ha with ha | ha
      · omega
      · have := large a ha
        omega
    exact (h 0 a c ha0 hac).2 ((hp.trans (List.sublist_append_right p _)).cons₂ 0)
  · rintro ⟨large,hs⟩ a b c hab hbc
    have tail_large : ∀ x ∈ M::s, 2 ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · omega
      · exact large x hx
    have pre_small : ∀ x ∈ 0::p, x ≤ 1 := by
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · omega
      · exact hb x hx
    have exclude (x : Nat) (hxc : x < c) (hw : [x,c,x].Sublist ((0::p) ++ M::s)) : False := by
      rcases aba_split hw with hu | hv | ⟨hu,hv⟩
      · have := pre_small c (hu.subset (by simp))
        omega
      · exact hs x c hxc hv
      · have := pre_small x hu
        have := tail_large x hv
        omega
    constructor
    · intro h
      exact exclude a (by omega) (((List.Sublist.refl [c,a]).cons b |>.cons₂ a).trans h)
    · intro h
      exact exclude b hbc (((List.Sublist.refl [b,c,b]).cons a).trans h)

private theorem skip_suffix {a : Nat} {w p s : List Nat} (ha : a ∉ s)
    (h : (w ++ [a]).Sublist (p ++ s)) : (w ++ [a]).Sublist p := by
  have hr : (a :: w.reverse).Sublist (s.reverse ++ p.reverse) := by simpa using h.reverse
  have hr' := skip_prefix s.reverse (by simpa using ha) hr
  simpa using hr'.reverse

/-- At any strict record, only the old support can constrain the new ABA-avoiding suffix. -/
theorem avoids_record_iff {p s : List Nat} {M : Nat} (h1 : 1 ∈ p)
    (hM : ∀ x ∈ 0::p, x < M) :
    Avoids ((0::p) ++ M::s) ↔
      Avoids (0::p) ∧ AvoidsABA (M::s) ∧ ∀ x ∈ 0::p, x ∉ M::s := by
  constructor
  · intro h
    have hM1 := hM 1 (List.mem_cons_of_mem 0 h1)
    have disj : ∀ x ∈ 0::p, x ∉ M::s := by
      intro x hx hs
      rcases List.mem_cons.mp hs with he | hs
      · exact (Nat.ne_of_lt (hM x hx)) he
      by_cases hx0 : x = 0
      · subst x
        exact (h 0 1 M (by decide) hM1).1
          (((List.singleton_sublist.mpr h1).cons₂ 0).append ((List.singleton_sublist.mpr hs).cons₂ M))
      · have hp := (List.mem_cons.mp hx).resolve_left hx0
        exact (h 0 x M (by omega) (hM x hx)).2
          (((List.singleton_sublist.mpr hp).cons₂ 0).append ((List.singleton_sublist.mpr hs).cons₂ M))
    refine ⟨h.sublist (List.sublist_append_left _ _), ?_, disj⟩
    intro x y hxy hab
    have hx := hab.subset (show x ∈ [x,y,x] by simp)
    have hx0 : 0 < x := by
      by_cases e : x = 0
      · subst x
        exact False.elim (disj 0 (by simp) hx)
      · omega
    exact (h 0 x y hx0 hxy).2 ((hab.trans (List.sublist_append_right p _)).cons₂ 0)
  · rintro ⟨hp,hs,hd⟩ a b c hab hbc
    obtain ⟨h₀,h₁⟩ := hp a b c hab hbc
    constructor
    · intro h
      by_cases ha : a ∈ M::s
      · have han : a ∉ 0::p := fun m => hd a m ha
        have h3 := ((List.Sublist.refl [c,a]).cons b |>.cons₂ a).trans h
        exact hs a c (by omega) (skip_prefix _ han h3)
      · exact h₀ (skip_suffix (w := [a,b,c]) ha h)
    · intro h
      by_cases hb : b ∈ M::s
      · have hbn : b ∉ 0::p := fun m => hd b m hb
        have h3 := ((List.Sublist.refl [b,c,b]).cons a).trans h
        exact hs b c hbc (skip_prefix _ hbn h3)
      · exact h₁ (skip_suffix (w := [a,b,c]) hb h)

end Ascent
