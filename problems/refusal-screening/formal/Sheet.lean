import Front
/-!
A single pre-offer list, and some ways of composing such lists.
The accepted sequence is itself part of the output. A zero-cost strategy
may still make irrevocable formal offers.
-/
namespace Screening

variable {V : Type} [DecidableEq V] {G : Goal V} {S A : World V}
  {p q l m : List V} {i : V} {b c : ℕ}

def Sheet (G : Goal V) (S : World V) (p : List V) (b : ℕ) : Prop :=
  ∃ l : List V, l.length ≤ b ∧ ∀ A, Sub A S → Agrees A l → Win G A p 0

def UniqueWorld (A : World V) := ∀ F H, A F → A H → F=H

def Few (S : World V) := ∀ i, (∀ F, S F → i ∈ F) ∨ UniqueWorld (No S i)

omit [DecidableEq V] in
theorem agreesFor (h : Agrees S l) (sub : Sub A S) (mem : ∀ x ∈ m, x ∈ l) :
    Agrees A m := by
  intro x hx
  rcases h x (mem x hx) with a|a
  · exact Or.inl (fun F hf => a F (sub F hf))
  · exact Or.inr (fun F hf => a F (sub F hf))

omit [DecidableEq V] in
theorem Win.restrict (w : Win G S p b) (sub : Sub A S) : Win G A p b := by
  induction w generalizing A with
  | finish h => exact .finish (fun F hf => h F (sub F hf))
  | pay x _ _ pos neg =>
    exact .pay x (pos (fun F hf => ⟨sub F hf.1,hf.2⟩)) (neg (fun F hf => ⟨sub F hf.1,hf.2⟩))
  | offer x _ _ pos neg =>
    exact .offer x (pos (fun F hf => ⟨sub F hf.1,hf.2⟩)) (neg (fun F hf => ⟨sub F hf.1,hf.2⟩))

omit [DecidableEq V] in
theorem Win.unique (w : Win G S p b) (un : UniqueWorld S) : Win G S p 0 := by
  induction w with
  | finish h => exact .finish h
  | @pay B p b i _ _ a d =>
    by_cases yes : ∀ F, B F → i ∉ F
    · exact (a (fun F H f h => un F H f.1 h.1)).restrict (fun F hf => ⟨hf,yes F hf⟩)
    · push Not at yes
      obtain ⟨H,hH,hm⟩ := yes
      apply (d (fun F H f h => un F H f.1 h.1)).restrict
      exact fun F hf => ⟨hf,(un H F hH hf) ▸ hm⟩
  | offer x _ _ a d =>
    exact .offer x (a (fun F H f h => un F H f.1 h.1)) (d (fun F H f h => un F H f.1 h.1))

omit [DecidableEq V] in
theorem Few.restrict (h : Few S) (sub : Sub A S) : Few A := by
  intro x
  rcases h x with z|z
  · exact Or.inl (fun F hf => z F (sub F hf))
  · exact Or.inr (fun F H hf hh => z F H ⟨sub F hf.1,hf.2⟩ ⟨sub H hh.1,hh.2⟩)

omit [DecidableEq V] in
theorem Sheet.grow (h : Sheet G S p b) (bound : b ≤ c) : Sheet G S p c := by
  obtain ⟨l,len,w⟩ := h
  exact ⟨l,len.trans bound,w⟩

omit [DecidableEq V] in
theorem Sheet.change (h : Sheet G S p b) (sub : Sub A S) : Sheet G A p b := by
  obtain ⟨l,len,w⟩ := h
  exact ⟨l,len,fun B hB => w B (fun F hf => sub F (hB F hf))⟩

omit [DecidableEq V] in
theorem emptySheet (w : Win G S p 0) : Sheet G S p b :=
  ⟨[],Nat.zero_le _,fun _ sub _ => w.restrict sub⟩

omit [DecidableEq V] in
theorem Sheet.combineOffer (a : Sheet G (Yes S i) (p++[i]) b)
    (d : Sheet G (No S i) p c) : Sheet G S p (b+c) := by
  obtain ⟨l,len,u⟩ := a
  obtain ⟨m,size,v⟩ := d
  refine ⟨l++m,by rw [List.length_append]; omega,?_⟩
  intro A sub h
  apply Win.offer i
  · exact u _ (fun F hf => ⟨sub F hf.1,hf.2⟩)
      (agreesFor h (fun _ hf => hf.1) (by intro x hx; simp [hx]))
  · exact v _ (fun F hf => ⟨sub F hf.1,hf.2⟩)
      (agreesFor h (fun _ hf => hf.1) (by intro x hx; simp [hx]))

omit [DecidableEq V] in
theorem Sheet.combinePay (a : Sheet G (Yes S i) p b)
    (d : Sheet G (No S i) p c) : Sheet G S p (b+c+1) := by
  obtain ⟨l,len,u⟩ := a
  obtain ⟨m,size,v⟩ := d
  refine ⟨i::(l++m),by simp; omega,?_⟩
  intro A sub h
  rcases h i (by simp) with yes|neg
  · exact u A (fun F hf => ⟨sub F hf,yes F hf⟩)
      (agreesFor h (fun _ hf => hf) (by intro x hx; simp [hx]))
  · exact v A (fun F hf => ⟨sub F hf,neg F hf⟩)
      (agreesFor h (fun _ hf => hf) (by intro x hx; simp [hx]))

omit [DecidableEq V] in
theorem oneStatic (w : Win G S p b) (few : Few S) : Sheet G S p b := by
  induction w with
  | finish h => exact emptySheet (.finish h)
  | pay i _ wn a d =>
    rcases few i with no|one
    · exact ((d (few.restrict (fun _ hf => hf.1))).change
        (fun F hf => ⟨hf,no F hf⟩)).grow (by omega)
    · exact Sheet.combinePay (a (few.restrict (fun _ hf => hf.1))) (emptySheet (wn.unique one) (b:=0))
  | offer i _ wn a d =>
    rcases few i with no|one
    · exact (d (few.restrict (fun _ hf => hf.1))).change (fun F hf => ⟨hf,no F hf⟩)
    · exact Sheet.combineOffer (a (few.restrict (fun _ hf => hf.1))) (emptySheet (wn.unique one) (b:=0))

end Screening
