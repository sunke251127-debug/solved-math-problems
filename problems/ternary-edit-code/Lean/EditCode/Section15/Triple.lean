import EditCode.Section15.Classification
import EditCode.FiveNative

namespace EditCode.FixedSection.Section15

abbrev V := Five.Vertex

def grp (s : Digit) (xs : List V) := xs.filter (fun v => Five.first v == s)

def triple (s t u : Digit) (a b d : Nat) : Bool :=
  let edge := Five.Packed.edge
  let last := fun chosen (us : List V) =>
    let vs := grp u us
    visit edge false (fun p _ => recognized p) vs.length d vs [] chosen
  let middle := fun chosen (us : List V) =>
    let vs := grp t us
    visit edge false last vs.length b vs (grp u us) chosen
  let vs := Five.anchors s
  visit edge false middle vs.length a vs (List.finRange 243) []

private theorem compatible_ne {α : Type} {R : α → α → Prop}
    (sym : ∀ {x y}, R x y → R y x) {xs : List α} (h : xs.Pairwise R)
    {x y} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : R x y := by
  induction xs with
  | nil => simp at hx
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hw _ ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact sym (hw x hxt)
      · exact ih hs hxt hy

structure Plan where
  s : Digit
  t : Digit
  u : Digit
  a : Nat
  b : Nat
  d : Nat

def plans : List Plan := [⟨0,1,2,5,5,5⟩,
  ⟨0,1,2,6,5,4⟩,⟨0,2,1,6,5,4⟩,⟨1,0,2,6,5,4⟩,
  ⟨1,2,0,6,5,4⟩,⟨2,0,1,6,5,4⟩,⟨2,1,0,6,5,4⟩,
  ⟨0,1,2,6,6,3⟩,⟨0,2,1,6,6,3⟩,⟨1,2,0,6,6,3⟩]

private theorem different : ∀ p ∈ plans, p.s ≠ p.t ∧ p.t ≠ p.u ∧ p.s ≠ p.u := by decide +kernel

private theorem pickplan : ∀ m n k : Fin 7, 15 ≤ m.val + n.val + k.val →
    plans.any (fun p => let get := fun i : Digit => if i=0 then m.val else if i=1 then n.val else k.val
      decide (p.a ≤ get p.s ∧ p.b ≤ get p.t ∧ p.d ≤ get p.u)) = true := by decide +kernel

theorem triple_classified (good : plans.all (fun p => triple p.s p.t p.u p.a p.b p.d) = true)
    (c : List V) (hc : c.Pairwise (fun x y => 3 ≤ editDistance (Five.digits x) (Five.digits y)))
    (hl : 15 ≤ c.length) : ∃ entry ∈ catalogue, ∀ x ∈ entry.core, x ∈ c.map prependZero := by
  let n := symbolCount c Five.first
  have cap (s : Digit) : n s < 7 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Five.Native.length_le_eleven_of_seven hc (s := s) h
    omega
  have hsum : 15 ≤ n 0 + n 1 + n 2 := by have ht := symbolCount_sum c Five.first; change 15 ≤ symbolCount c Five.first 0 + symbolCount c Five.first 1 + symbolCount c Five.first 2; omega
  have selected := pickplan ⟨n 0,cap 0⟩ ⟨n 1,cap 1⟩ ⟨n 2,cap 2⟩ hsum
  obtain ⟨p,hp,hcounts⟩ := List.any_eq_true.mp selected
  have get (i : Digit) : (if i=0 then n 0 else if i=1 then n 1 else n 2) = n i := by
    have opts : ∀ j : Digit, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases opts i with rfl | rfl | rfl <;> rfl
  have hcounts' := of_decide_eq_true hcounts
  simp only [get] at hcounts'
  obtain ⟨ha,hb,hd⟩ := hcounts'
  have dg := different p hp
  let E := Five.Packed.edge
  have he := hc.imp (S := fun a b => E a b = true) (fun {_ _} h => Five.Packed.edge_of_compatible h)
  have hv (s : Digit) : (grp s c).Pairwise (fun a b => E a b = true) := he.sublist (List.filter_sublist ..)
  have inC {s : Digit} {x : V} (h : x ∈ grp s c) := (List.mem_filter.mp h).1
  have cross {s t : Digit} (ne : s ≠ t) (x : V) (hx : x ∈ grp s c) (y : V) (hy : y ∈ grp t c) : E x y = true := by
    apply compatible_ne (R := fun a b => E a b = true) Five.Packed.symm he (inC hx) (inC hy)
    rintro rfl
    exact ne ((beq_iff_eq.mp (List.mem_filter.mp hx).2).symm.trans (beq_iff_eq.mp (List.mem_filter.mp hy).2))
  have ok := List.all_eq_true.mp good p hp
  let A := grp p.s c
  let B := grp p.t c
  let D := grp p.u c
  obtain ⟨one,us,h1,hu,ok1⟩ := visit_complete E false _ Five.Packed.symm Five.Packed.irrefl
    (Nat.le_refl _) (hv p.s) (fun x hx => List.mem_filter.mpr ⟨by simp, (List.mem_filter.mp hx).2⟩)
    ha (B := B++D) (fun x hx y hy => (List.mem_append.mp hy).elim (cross dg.1 x hx y) (cross dg.2.2 x hx y))
    (by simp : ∀ y ∈ B++D, y ∈ List.finRange 243) ok
  obtain ⟨two,vs,h2,hv2,ok2⟩ := visit_complete E false _ Five.Packed.symm Five.Packed.irrefl
    (Nat.le_refl _) (hv p.t)
    (fun x hx => List.mem_filter.mpr ⟨hu x (List.mem_append_left D hx),(List.mem_filter.mp hx).2⟩)
    hb (B := D) (cross dg.2.1)
    (fun x hx => List.mem_filter.mpr ⟨hu x (List.mem_append_right B hx),(List.mem_filter.mp hx).2⟩) ok1
  obtain ⟨three,_,h3,_,hit⟩ := visit_complete E false _ Five.Packed.symm Five.Packed.irrefl
    (Nat.le_refl _) (hv p.u) (fun x hx => List.mem_filter.mpr ⟨hv2 x hx,(List.mem_filter.mp hx).2⟩)
    hd (B := []) (by simp) (by simp) ok2
  obtain ⟨entry,hm,sub⟩ := List.any_eq_true.mp hit
  refine ⟨entry,hm,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp sub x hx))
  refine List.mem_map.mpr ⟨y,?_,rfl⟩
  rcases h3 y hy with h | h
  · exact inC h
  rcases h2 y h with h | h
  · exact inC h
  rcases h1 y h with h | h
  · exact inC h
  · simp at h

end EditCode.FixedSection.Section15
