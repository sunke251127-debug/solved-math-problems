import Upper
/-!
Each step buys a whole list BEFORE seeing any replies from it. Once the first
free offer has been made, no additional paid probes are available. An empty list
can be suppressed. The branching quantifier includes empty information sets.
-/
namespace Screening
variable {V : Type} [DecidableEq V]
variable {G : Goal V} {S : World V} {r b t k : ℕ}

def Agrees (S : World V) (q : List V) :=
  ∀ i ∈ q, (∀ F, S F → i ∉ F) ∨ (∀ F, S F → i ∈ F)

inductive Front (G : Goal V) (t : ℕ) : ℕ → World V → Prop where
  | stop {k S} : Win G S [] 0 → Front G t k S
  | step {k S} (q : List V) : q.length ≤ t →
      (∀ A, Sub A S → Agrees A q → Front G t k A) → Front G t (k+1) S

omit [DecidableEq V] in
theorem buyList (q : List V) (next : ∀ A, Sub A S → Agrees A q → Win G A [] b) :
    Win G S [] (b+q.length) := by
  induction q generalizing S with
  | nil => simpa using next S (by intro F h; exact h) (by simp [Agrees])
  | cons i q ih =>
    rw [List.length_cons,← Nat.add_assoc]
    apply Win.pay i
    · apply ih
      intro A h un
      apply next A (fun F hf => (h F hf).1)
      intro j hj
      rcases List.mem_cons.mp hj with e|m
      · subst j; exact Or.inl (fun F hf => (h F hf).2)
      · exact un j m
    · apply ih
      intro A h un
      apply next A (fun F hf => (h F hf).1)
      intro j hj
      rcases List.mem_cons.mp hj with e|m
      · subst j; exact Or.inr (fun F hf => (h F hf).2)
      · exact un j m

omit [DecidableEq V] in
theorem Front.compile (w : Front G t k S) : Win G S [] (k*t) := by
  induction w with
  | stop win => exact win.mono (Nat.zero_le _)
  | @step k U q h next ih =>
    apply (buyList q (b := k*t) ih).mono
    rw [Nat.succ_mul]
    omega

-- Keep the head as a future free offer. Carry out the paid part of the
-- contingency plan exactly as if that head were going to say no.
omit [DecidableEq V] in
theorem defer (i : V) {B : World V} (plan : Front G t k B)
    (sub : Sub (No S i) B)
    (good : ∀ A, Sub A (Yes S i) → Win G A [i] 0) : Front G t k S := by
  -- Include a restriction lemma for arbitrary information predicates.
  have restrict : ∀ {A U : World V} {p b}, Win G A p b → Sub U A → Win G U p b := by
    intro A U p b w
    induction w generalizing U with
    | finish f => exact fun h => .finish (fun F hf => f F (h F hf))
    | pay j _ _ pos neg =>
       intro h
       exact .pay j (pos (fun F hf => ⟨h F hf.1,hf.2⟩)) (neg (fun F hf => ⟨h F hf.1,hf.2⟩))
    | offer j _ _ pos neg =>
       intro h
       exact .offer j (pos (fun F hf => ⟨h F hf.1,hf.2⟩)) (neg (fun F hf => ⟨h F hf.1,hf.2⟩))
  induction plan generalizing S with
  | stop w =>
     apply Front.stop
     exact .offer i (good _ (fun _ f => f)) (restrict w sub)
  | @step n U q tq _ ih =>
     apply Front.step q tq
     intro A ss all
     have sn : Sub (No A i) U := fun F hf => sub F ⟨ss F hf.1,hf.2⟩
     have uniform : Agrees (No A i) q := by
       intro j hj
       rcases all j hj with p|p
       · exact Or.inl (fun F hf => p F hf.1)
       · exact Or.inr (fun F hf => p F hf.1)
     exact ih _ sn uniform (fun _ hf => hf)
       (fun P sp => good _ (fun F hf => ⟨ss F (sp F hf).1,(sp F hf).2⟩))

theorem frontStep (cert : Certificates G r t) (m : ℕ)
    (R : Finset V) (hr : R.card + m = r)
    (hs : ∀ F, S F → R ⊆ F ∧ F.card ≤ r) : Front G t m S := by
  induction m generalizing R S with
  | zero =>
    apply Front.stop
    simpa using retry cert 0 R hr hs
  | succ m ih =>
    obtain ⟨i,q,z,hq,hc,hb⟩ := cert R (by omega)
    have recov : ∀ j ∈ i::q, ∀ A, Sub A S → (∀ F, A F → j ∈ F) → Front G t m A := by
      intro j hj A hA bad
      apply ih (insert j R)
      · rw [Finset.card_insert_of_notMem (hc j hj)]
        omega
      · intro F hf
        exact ⟨Finset.insert_subset (bad F hf) (hs F (hA F hf)).1,(hs F (hA F hf)).2⟩
    apply Front.step q hq
    intro A hA uniform
    by_cases h : ∃ j ∈ q, ∀ F, A F → j ∈ F
    · obtain ⟨j,hj,bad⟩ := h
      exact recov j (by simp [hj]) A hA bad
    have safe : ∀ F, A F → Clear F q := by
      intro F hf j hj
      exact ((uniform j hj).resolve_right (fun f => h ⟨j,hj,f⟩)) F hf
    have w : Front G t m (No A i) :=
      recov i (by simp) _ (fun F hf => hA F hf.1) (fun _ hf => hf.2)
    apply defer i w (fun _ f => f)
    intro P sub
    apply known q (fun F hf => safe F (sub F hf).1)
    intro U su
    apply playBonus _ _ hb
    intro F hf j hj
    rcases List.mem_cons.mp hj with e|mem
    · subst j; exact (sub F (su F hf)).2
    · exact safe F (sub F (su F hf)).1 j mem

theorem frontUpper (cert : Certificates G r t) :
    Front G t r (Budget V r) :=
  frontStep cert r ∅ (by simp) (fun _ hf => ⟨Finset.empty_subset _,hf⟩)
end Screening
