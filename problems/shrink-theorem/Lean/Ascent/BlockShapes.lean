import Ascent.StructureRelabel
import Mathlib.Data.List.Chain

namespace Ascent

/-- A compressed record block on precisely the ordered alphabet `0,…,d`. -/
structure IsBlockShape (d : Nat) (w : List Nat) : Prop where
  head : w.head? = some d
  support : ∀ x, x ∈ w ↔ x ≤ d
  compact : w.IsChain (· ≠ ·)
  avoids : AvoidsABA w

namespace BlockInsertion

/-- In a compressed ABA-avoiding word the minimum label occurs at most once. -/
theorem count_zero_le_one {w : List Nat} (hc : w.IsChain (· ≠ ·)) (ha : AvoidsABA w) :
    w.count 0 ≤ 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a = 0
    · subst a
      have hn : 0 ∉ w := by
        cases w with
        | nil => simp
        | cons b s =>
          have hb := (List.isChain_cons_cons.mp hc).1
          intro hm
          have hs := (List.mem_cons.mp hm).resolve_left hb
          exact ha 0 b (by omega) (((List.singleton_sublist.mpr hs).cons₂ b).cons₂ 0)
      simp [List.count_eq_zero_of_not_mem hn]
    · have ht := ih hc.tail (ha.sublist ((List.Sublist.refl w).cons a))
      simpa [List.count_cons,h] using ht

theorem compact_sublist_stutter {pat P Q : List Nat} {a : Nat}
    (hc : pat.IsChain (· ≠ ·)) :
    pat.Sublist (P ++ a::a::Q) ↔ pat.Sublist (P ++ a::Q) := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
    apply hu.append
    rcases List.sublist_cons_iff.mp hv with h | ⟨v',rfl,hv'⟩
    · exact h
    rcases List.sublist_cons_iff.mp hv' with h | ⟨v'',rfl,_⟩
    · exact h.cons₂ a
    · exact False.elim ((List.isChain_append_cons_cons.mp hc).2.1 rfl)
  · intro h
    exact h.trans (((List.Sublist.refl (a::Q)).cons a).append_left P)

private theorem avoids_stutter {P Q : List Nat} {a : Nat} :
    AvoidsABA (P ++ a::a::Q) ↔ AvoidsABA (P ++ a::Q) := by
  have equiv (x y : Nat) (hl : x < y) := compact_sublist_stutter (P := P) (Q := Q) (a := a)
    (pat := [x,y,x]) (by simp [List.isChain_cons_cons, Nat.ne_of_lt hl, (Nat.ne_of_lt hl).symm])
  exact ⟨fun h x y hl hs => h x y hl ((equiv x y hl).mpr hs),
    fun h x y hl hs => h x y hl ((equiv x y hl).mp hs)⟩

private theorem avoids_separate_zero {P Q : List Nat} (hP : 0 ∉ P) (hQ : 0 ∉ Q) :
    AvoidsABA (P ++ 0::Q) ↔ AvoidsABA (P ++ Q) := by
  constructor
  · intro h
    exact h.sublist ((List.Sublist.refl Q).cons 0 |>.append_left P)
  · intro h x y hl hw
    by_cases hx : x = 0
    · subst x
      have hn := hw.count_le 0
      have hy : y ≠ 0 := by omega
      simp [hy,List.count_eq_zero_of_not_mem hP,List.count_eq_zero_of_not_mem hQ] at hn
    · have hy : y ≠ 0 := by omega
      have filter_id (v : List Nat) (ht : 0 ∉ v) : v.filter (· != 0) = v :=
        List.filter_eq_self.mpr (fun a ha => by
          have hne : a ≠ 0 := fun he => ht (he ▸ ha)
          simp [hne])
      have hf := hw.filter (· != 0)
      exact h x y hl (by simpa [hx,hy,filter_id _ hP,filter_id _ hQ] using hf)

/-- The selected slot is the one immediately after `pivot`. In the doubled case
    the right copy of `pivot` is inserted as well. -/
structure Mark where
  left : List Nat
  pivot : Nat
  right : List Nat
  double : Bool
deriving DecidableEq

def Mark.parent (g : Mark) := g.left ++ g.pivot::g.right
def Mark.rawRight (g : Mark) := if g.double then g.pivot::g.right else g.right
def Mark.child (g : Mark) :=
  g.left.map Nat.succ ++ g.pivot.succ::0::g.rawRight.map Nat.succ

theorem Mark.child_avoids (g : Mark) : AvoidsABA g.child ↔ AvoidsABA g.parent := by
  let P := (g.left++[g.pivot]).map Nat.succ
  let Q := g.rawRight.map Nat.succ
  have he : g.child = P ++ 0::Q := by simp [Mark.child,P,Q]
  rw [he,avoids_separate_zero (by simp [P]) (by simp [Q])]
  change AvoidsABA (((g.left++[g.pivot]).map Nat.succ) ++ g.rawRight.map Nat.succ) ↔ _
  rw [← List.map_append, avoidsABA_map_iff (show StrictMono Nat.succ from fun _ _ h => Nat.succ_lt_succ h)]
  cases g with
  | mk l a r b =>
    cases b <;> simp [Mark.rawRight,Mark.parent,avoids_stutter]

theorem Mark.child_mem_succ (g : Mark) (x : Nat) : x+1 ∈ g.child ↔ x ∈ g.parent := by
  cases g with
  | mk l a r b =>
    cases b <;> simp [Mark.child,Mark.rawRight, Mark.parent,or_left_comm]

@[simp] theorem Mark.child_mem_zero (g : Mark) : 0 ∈ g.child := by simp [Mark.child]

theorem Mark.child_head (g : Mark) : g.child.head? = g.parent.head?.map Nat.succ := by
  cases g with
  | mk l a r b => cases l <;> rfl

def Mark.noEqualNext (g : Mark) : Prop := g.right.head? ≠ some g.pivot

private theorem map_chain (w : List Nat) :
    (w.map Nat.succ).IsChain (· ≠ ·) ↔ w.IsChain (· ≠ ·) := by
  simp [List.isChain_map]

theorem Mark.parent_noEqualNext (g : Mark) (h : g.parent.IsChain (· ≠ ·)) :
    g.noEqualNext := by
  have ht := (List.isChain_split.mp h).2
  cases g with
  | mk l a r b =>
    cases r with
    | nil => simp [Mark.noEqualNext]
    | cons x s =>
      have hne := (List.isChain_cons_cons.mp ht).1
      simpa [Mark.noEqualNext,ne_comm] using hne

theorem Mark.child_compact (g : Mark) (hg : g.noEqualNext) :
    g.child.IsChain (· ≠ ·) ↔ g.parent.IsChain (· ≠ ·) := by
  have hleft : (g.left.map Nat.succ ++ [g.pivot.succ]).IsChain (· ≠ ·) ↔
      (g.left++[g.pivot]).IsChain (· ≠ ·) := by simpa using map_chain (g.left++[g.pivot])
  rw [Mark.child, List.isChain_append_cons_cons, hleft, Mark.parent,List.isChain_split]
  cases g with
  | mk l a r b =>
    cases b <;> cases r with
    | nil => simp [Mark.rawRight,List.isChain_cons_cons]
    | cons x s =>
      have hn : a ≠ x := by simpa [Mark.noEqualNext,ne_comm] using hg
      have ht := map_chain (x::s)
      simp only [List.map_cons] at ht
      simp [Mark.rawRight,List.isChain_cons_cons,ht,hn]

theorem Mark.child_shape_iff {d : Nat} (g : Mark) (hg : g.noEqualNext) :
    IsBlockShape (d+1) g.child ↔ IsBlockShape d g.parent := by
  constructor
  · intro h
    refine ⟨?_,fun x => ?_,(g.child_compact hg).mp h.compact,g.child_avoids.mp h.avoids⟩
    · have he := g.child_head.symm.trans h.head
      cases hh : g.parent.head? <;> simp [hh] at he ⊢
      exact he
    · simpa [g.child_mem_succ] using h.support (x+1)
  · intro h
    refine ⟨by simp [g.child_head,h.head],?_,(g.child_compact hg).mpr h.compact,g.child_avoids.mpr h.avoids⟩
    intro x
    cases x with
    | zero => simp
    | succ x => simpa [g.child_mem_succ] using h.support x

theorem Mark.child_shape {d : Nat} (g : Mark) (h : IsBlockShape d g.parent) :
    IsBlockShape (d+1) g.child := (g.child_shape_iff (g.parent_noEqualNext h.compact)).mpr h

end BlockInsertion
end Ascent
