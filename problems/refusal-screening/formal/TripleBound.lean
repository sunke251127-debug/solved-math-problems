import TripleCount

/-! From a minimum transversal of the original hypergraph to an
edge-critical core. No critical-support estimate is assumed. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {H G : Fam α} {T : Finset α} {K b t M : ℕ}

def Minimum (H : Fam α) (T : Finset α) :=
  Meets H T ∧ ∀ S : Finset α, Meets H S → T.card ≤ S.card

def Critical (G : Fam α) (t : ℕ) :=
  (∃ T : Finset α, Minimum G T ∧ T.card=t) ∧
    ∀ e ∈ G, ∃ B : Finset α, B.card<t ∧ Meets (G.erase e) B

omit [LinearOrder α] in
theorem Minimum.keep (q : Minimum H T) (p : Keeps G H b) (l : T.card ≤ b+1) :
    Minimum G T := by
  refine ⟨q.1.down p.1,?_⟩
  intro S m
  by_cases h : S.card ≤ b
  · exact q.2 S (p.2 S h m)
  · omega

theorem Minimum.localize (q : Minimum G T) {W : Finset α} (h : Meets G W) :
    T.card ≤ (W ∩ supp G).card := by
  apply q.2
  intro e em
  obtain ⟨x,a,u⟩ := h e em
  exact ⟨x,a,mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨e,em,a⟩⟩⟩

theorem Minimum.sub (q : Minimum G T) : T ⊆ supp G := by
  have e := eq_of_subset_of_card_le inter_subset_left (q.localize q.1)
  exact e ▸ (show T ∩ supp G ⊆ supp G from inter_subset_right)

/-- The protected part is itself an actual critical subfamily.
This form permits the use of any critical-case bound. -/
theorem rank_three [Fintype α] (r : Ranked H 3) (q : Minimum H T)
    (ht : 0 < T.card) (top : T.card ≤ K)
    (env : ∀ m : ℕ, 1≤m → m≤K-T.card → m * capacity T.card (K-m) ≤ M) :
    ∃ F ⊆ H, Critical F T.card ∧
      (unionMin H K).card ≤ (supp F).card + M + T.card*(K-T.card) := by
  obtain ⟨G,g,tag⟩ := thin H (K-1)
  have qg := q.keep g (by omega)
  obtain ⟨F,p,u⟩ := thin G (T.card-1)
  have qf := qg.keep p (by omega)
  have cr : Critical F T.card := by
    refine ⟨⟨T,qf,rfl⟩,?_⟩
    intro e em
    obtain ⟨B,bc,_,meet⟩ := u e em
    exact ⟨B,by omega,meet⟩
  have prot : ∀ e ∈ G, ¬e ⊆ supp F → ∀ B : Finset α, Meets (G.erase e) B →
      T.card ≤ (B ∩ supp F).card := by
    intro e _ en B meet
    apply qf.localize
    apply meet.down
    intro f fm
    refine mem_erase.mpr ⟨?_,p.1 fm⟩
    rintro rfl
    exact en (fun _ h => mem_biUnion.mpr ⟨f,fm,h⟩)
  have sm : unionMin H K ⊆ supp G := by
    have a := keepSupp g
    rw [Nat.sub_add_cancel (show 1 ≤ K by omega)] at a
    exact a
  refine ⟨F,p.1.trans g.1,cr,(card_le_card sm).trans ?_⟩
  exact compressed_support (fun e m => r e (g.1 m)) qg.1 ht qf.sub tag top prot env

end Screening.Hits
