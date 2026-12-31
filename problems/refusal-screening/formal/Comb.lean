import Ratio
/-!
Structural lower certificate for the two-refusal comb. Nothing in Tooth or
Spine quantifies over algorithms. A side exit has disjoint two-point cuts,
and at one refusal its paths have a forced final letter. The connection to
a concrete assignment gadget is made separately in the paper.
-/
namespace Screening
namespace Comb
open Ratio Finset

variable {V : Type} [DecidableEq V] {P : List V → Prop} {p : List V}
  {S : World V} {X U Y R : Finset V} {n b : ℕ}

-- Even if failed offers have occurred, a word followed in X can be followed
-- up to (but not necessarily including) its last letter when only that
-- as-yet-unaccepted letter is added to X.
theorem lastStep (w : Win (goal P) S p b) (zero : b=0) (live : S X) :
    ∃ z, P (p++z) ∧ Clear X z ∧ ∀ a e, z=a++[e] → e ∉ a → S (insert e X) →
      ∃ u, P (p++a++u) ∧ Clear (insert e X) u := by
  induction w with
  | finish h =>
    refine ⟨[],by simpa using (h X live).1, by simp [Clear],?_⟩
    intro a e eq
    have len := congrArg List.length eq
    simp at len
  | pay => omega
  | @offer B q b x yes no ih iy =>
    by_cases hx : x ∈ X
    · obtain ⟨z,h,c,r⟩ := iy zero ⟨live,hx⟩
      exact ⟨z,h,c,fun a e eq m k => r a e eq m ⟨k,mem_insert_of_mem hx⟩⟩
    obtain ⟨z,h,c,r⟩ := ih zero ⟨live,hx⟩
    refine ⟨x::z,by simpa using h,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with e|m
      · subst i; exact hx
      exact c _ m
    intro a e eq m k
    cases a with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨u,g,v⟩ := no.continuation (insert x X) ⟨k,mem_insert_self _ _⟩
      exact ⟨u,by simpa using g,fun i hi => v i (List.mem_append_right _ hi)⟩
    | cons y a =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      simp only [List.mem_cons,not_or] at m
      obtain ⟨u,g,c⟩ := r a e eq m.2 ⟨k,by simp [Ne.symm m.1,hx]⟩
      exact ⟨u,by simpa using g,c⟩

-- Expensive exits have n pairwise disjoint sets of at most two vertices.
-- Deleting even one set blocks every success through the given exit.
def Cuts (P : List V → Prop) (p : List V) (U : Finset V) (n : ℕ) (i : V) :=
  ∃ D : Fin n → Finset V,
    (∀ j, D j ⊆ U ∧ (D j).card ≤ 2 ∧ i ∉ D j ∧
      ∀ z, P (p++[i]++z) → ¬ Clear (D j) z) ∧
    (∀ j k, j≠k → Disjoint (D j) (D k))

-- When the preferred next letter x refuses, any admissible completion
-- has a last letter, unvisited and forced after its preceding prefix.
def Tooth (P : List V → Prop) (p : List V) (x : V) (R : Finset V) :=
  ∀ z, P (p++z) → Clear {x} z → ∃ a e, z=a++[e] ∧ e ∉ a ∧ e ∈ R ∧
    ∀ u, P (p++a++u) → e ∈ u

inductive Spine (P : List V → Prop) : List V → Finset V → ℕ → Prop where
  | tip {p U} : ¬ P p → (∀ i, Cuts P p U 1 i) → Spine P p U 1
  | next {p U n} (x : V) (R : Finset V) :
      ¬ P p → x ∈ R → R ⊆ U → (∀ i, i≠x → Cuts P p U (n+1) i) →
      Tooth P p x R → Spine P (p++[x]) (U \ R) n → Spine P p U (n+1)

def Hidden (U Y : Finset V) : World V := fun F => F ⊆ U ∧ OpenSet Y F

theorem costly (i : V) (h : Cuts P p U n i)
    (w : Win (goal P) (Yes (Hidden U Y) i) (p++[i]) 0) : n ≤ Y.card := by
  obtain ⟨D,cuts,dis⟩ := h
  have pick : ∀ j, ∃ y, y ∈ D j ∧ y ∈ Y := by
    intro j
    obtain ⟨sub,bound,clear,block⟩ := cuts j
    by_contra missed
    have hit : Yes (Hidden U Y) i (D j) :=
      ⟨⟨sub,bound,fun y hy hm => missed ⟨y,hm,hy⟩⟩,clear⟩
    obtain ⟨z,hz,ok⟩ := w.continuation _ hit
    exact block z hz (fun v hv => ok v (List.mem_append_right _ hv))
  choose f hf using pick
  have inj : Function.Injective f := by
    intro j k eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis j k ne) (hf j).1 (eq.symm ▸ (hf k).1)
  have bound := Finset.card_le_card (show Finset.univ.image f ⊆ Y by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (hf j).2)
  simpa [card_image_of_injective _ inj] using bound

theorem needOne {x : V} (hx : x ∈ R) (hr : R ⊆ U) (tooth : Tooth P p x R)
    (w : Win (goal P) (No (Hidden U Y) x) p 0) : ∃ z ∈ Y, z ∈ R := by
  by_contra miss
  have ex : No (Hidden U Y) x {x} :=
    ⟨⟨singleton_subset_iff.mpr (hr hx),by simp,by
      intro y hy m
      exact miss ⟨y,hy,(mem_singleton.mp m).symm ▸ hx⟩⟩,by simp⟩
  obtain ⟨z,good,ok,step⟩ := lastStep w rfl ex
  obtain ⟨a,e,eq,fresh,he,d⟩ := tooth z good ok
  have also : No (Hidden U Y) x (insert e {x}) := by
    refine ⟨⟨insert_subset (hr he) ex.1.1,?_,?_⟩,by simp⟩
    · by_cases en : e=x <;> simp [en]
    intro y hy hm
    rcases mem_insert.mp hm with same|ha
    · subst y; exact miss ⟨e,hy,he⟩
    exact ex.1.2.2 y hy ha
  obtain ⟨u,g,c⟩ := step a e eq fresh also
  exact c e (d u g) (mem_insert_self _ _)

theorem lower (h : Spine P p U n) (w : Win (goal P) (Hidden U Y) p 0) :
    n ≤ Y.card := by
  induction h generalizing Y with
  | tip ng all =>
    cases w with
    | finish f => exact (ng (f ∅ ⟨by simp,by simp [OpenSet]⟩).1).elim
    | offer i yes _ => exact costly i (all i) yes
  | @next p U n x R ng hx sub alt tooth _ ih =>
    cases w with
    | finish f => exact (ng (f ∅ ⟨by simp,by simp [OpenSet]⟩).1).elim
    | offer i yes no =>
      by_cases eq : i=x
      · subst i
        obtain ⟨z,hz,hr⟩ := needOne hx sub tooth no
        have root := ih (Y:=Y.erase z) (yes.restrict (by
          intro F hf
          have incl : F ⊆ U := fun a ha => (mem_sdiff.mp (hf.1 ha)).1
          refine ⟨⟨incl,hf.2.1,?_⟩,fun m => (mem_sdiff.mp (hf.1 m)).2 hx⟩
          intro y hy m
          by_cases e : y=z
          · subst y; exact (mem_sdiff.mp (hf.1 m)).2 hr
          exact hf.2.2 y (mem_erase.mpr ⟨e,hy⟩) m))
        rw [card_erase_of_mem hz] at root
        have := card_pos.mpr (show Y.Nonempty from ⟨z,hz⟩)
        omega
      · exact costly i (alt i eq) yes

-- Variable costs of pre-offer batches. Sum along each branch is bounded by b.
inductive Pre (P : List V → Prop) : World V → ℕ → Prop where
  | stop {S b} : Win (goal P) S [] 0 → Pre P S b
  | probe {S b} (q : List V) : (∀ A, Sub A S → Agrees A q → Pre P A b) →
      Pre P S (b+q.length)

theorem allYes (w : Pre P S b) (sub : Sub (Hidden U Y) S) :
    ∃ Z, Z.card ≤ Y.card+b ∧ Win (goal P) (Hidden U Z) [] 0 := by
  induction w generalizing Y with
  | stop done => exact ⟨Y,by omega,done.restrict sub⟩
  | @probe S b q _ ih =>
    let W := Y ∪ q.toFinset
    have hs : Sub (Hidden U W) S := fun F hf => sub F
      ⟨hf.1,hf.2.1,fun x hx => hf.2.2 x (mem_union_left _ hx)⟩
    have uniform : Agrees (Hidden U W) q := by
      intro i hi
      exact Or.inl (fun F hf => hf.2.2 i (mem_union_right _ (by simpa using hi)))
    obtain ⟨Z,len,win⟩ := ih _ hs uniform (Y:=W) (fun _ hf => hf)
    refine ⟨Z,?_,win⟩
    have bound : W.card ≤ Y.card+q.toFinset.card := card_union_le _ _
    have := List.toFinset_card_le q
    omega

theorem preLower (h : Spine P [] U n) (w : Pre P (Budget V 2) b) : n ≤ b := by
  obtain ⟨Z,l,win⟩ := allYes w (Y:=∅) (U:=U) (fun _ hf => hf.2.1)
  simpa using (lower h win).trans l

end Comb
end Screening
