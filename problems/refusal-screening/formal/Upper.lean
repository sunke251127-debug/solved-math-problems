import Game
/-!
A certificate consists of a first offer, at most t other necessary moves, and a
bonus suffix. The latter may stop at its first refusal, but is carried to the
end when it is clear. The target G can depend on the actual fixed world.
-/
namespace Screening
variable {V : Type} [DecidableEq V]
variable {G : Goal V} {S : World V} {p z : List V} {r t b : ℕ}

def Bonus (G : Goal V) (S : World V) (p z : List V) : Prop :=
  (∀ F, S F → Clear F z → G F (p ++ z)) ∧
  (∀ F, S F → ∀ u i w, z = u ++ i :: w → Clear F u → i ∈ F → G F (p ++ u))

def Certificates (G : Goal V) (r t : ℕ) : Prop :=
  ∀ R : Finset V, R.card ≤ r →
    ∃ (i : V) (q z : List V), q.length ≤ t ∧ Clear R (i :: q) ∧
      Bonus G (fun F => Clear F (i :: q)) (i :: q) z

omit [DecidableEq V] in
theorem playBonus (A : World V) (h : Sub S A) (hb : Bonus G A p z) :
    Win G S p b := by
  induction z generalizing S A p with
  | nil =>
      apply Win.finish
      intro F hf
      simpa using hb.1 F (h F hf) (by simp [Clear])
  | cons i z ih =>
      apply Win.offer i
      · apply ih (Yes A i) (fun F hf => ⟨h F hf.1,hf.2⟩)
        constructor
        · intro F hf hz
          have hc : Clear F (i::z) := by
            intro j hj
            rcases List.mem_cons.mp hj with e|m
            · subst j; exact hf.2
            · exact hz j m
          simpa using hb.1 F hf.1 hc
        · intro F hf u j w he hu hj
          have hc : Clear F (i::u) := by
            intro v hv
            rcases List.mem_cons.mp hv with e|m
            · subst v; exact hf.2
            · exact hu v m
          simpa using hb.2 F hf.1 (i :: u) j w (by simp [he]) hc hj
      · apply Win.finish
        intro F hf
        simpa using hb.2 F (h F hf.1) [] i z rfl (by simp [Clear]) hf.2

theorem retry (cert : Certificates G r t) (k : ℕ)
    (R : Finset V) (hr : R.card + k = r)
    (hs : ∀ F, S F → R ⊆ F ∧ F.card ≤ r) : Win G S [] (k*t) := by
  induction k generalizing R S with
  | zero =>
      obtain ⟨i,q,z,_,clear,hb⟩ := cert R (by omega)
      have hc : ∀ F, S F → Clear F (i::q) := by
        intro F hf
        have eq := Finset.eq_of_subset_of_card_le (hs F hf).1
          (show F.card ≤ R.card by have := (hs F hf).2; omega)
        rwa [←eq]
      apply known (i::q) hc
      intro A ha
      exact playBonus _ (fun F hf => hc F (ha F hf)) hb
  | succ k ih =>
      obtain ⟨i,q,z,hq,clear,hb⟩ := cert R (by omega)
      have restart : ∀ j ∈ i::q, ∀ A, Sub A S → (∀ F, A F → j ∈ F) → Win G A [] (k*t) := by
        intro j hj A ha hn
        apply ih (insert j R)
        · rw [Finset.card_insert_of_notMem (clear j hj)]
          omega
        · intro F hf
          exact ⟨Finset.insert_subset (hn F hf) (hs F (ha F hf)).1, (hs F (ha F hf)).2⟩
      apply Win.mono (b := k*t + q.length) _ (by rw [Nat.succ_mul]; omega)
      apply screen q
      · intro B hB hc
        apply Win.offer i
        · apply known q (fun F hf => hc F hf.1)
          intro C hC
          have good : Sub C (fun F => Clear F (i::q)) := by
            intro F hf j hj
            rcases List.mem_cons.mp hj with e|m
            · subst j; exact (hC F hf).2
            · exact hc F (hC F hf).1 j m
          exact playBonus _ good hb
        · exact restart i (by simp) _ (fun F hf => hB F hf.1) (fun _ hf => hf.2)
      · exact fun j hj => restart j (by simp [hj])

theorem adaptiveUpper (cert : Certificates G r t) :
    Win G (Budget V r) [] (r*t) :=
  retry cert r ∅ (by simp) (fun _ hf => ⟨Finset.empty_subset _,hf⟩)

end Screening
