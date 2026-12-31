import HitDual

/-! A packing is a subfamily with a common codegree cap. We maximize
the size of its support, not its number of edges. -/
namespace Screening.Packing
open Finset Screening.Pairs Screening.Hits
variable {α : Type} [LinearOrder α]
  {G A F : Fam α} {P e f : Finset α} {x y : α} {k c : ℕ}

def cone (A : Fam α) (P : Finset α) : Fam α :=
  A.filter (fun e => P ⊆ e)

theorem mem_cone : e ∈ cone A P ↔ e ∈ A ∧ P ⊆ e := mem_filter

def degree (A : Fam α) (v : α) := (cone A {v}).card

theorem mem_support : x ∈ supp A ↔ ∃ e ∈ A, x ∈ e := by simp [supp]

theorem pos_iff : 0<degree A x ↔ x ∈ supp A := by
  rw [degree,card_pos,mem_support]
  constructor
  · rintro ⟨e,m⟩
    exact ⟨e,(mem_cone.mp m).1,singleton_subset_iff.mp (mem_cone.mp m).2⟩
  · rintro ⟨e,m,q⟩
    exact ⟨e,mem_cone.mpr ⟨m,singleton_subset_iff.mpr q⟩⟩

theorem out_zero (n : x ∉ supp A) : degree A x=0 :=
  Nat.eq_zero_of_not_pos (fun h => n (pos_iff.mp h))

theorem cone_one (n : x ∉ supp A) (q : x ∈ P) : (cone A P).card=0 := by
  have h : cone A P = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e m
    obtain ⟨a,b⟩ := mem_cone.mp m
    exact n (mem_support.mpr ⟨e,a,b q⟩)
  rw [h,card_empty]

theorem cone_add (P : Finset α) (n : f ∉ A) :
    (cone (insert f A) P).card = (cone A P).card + if P ⊆ f then 1 else 0 := by
  have v : f ∉ cone A P := fun h => n (mem_cone.mp h).1
  by_cases a : P ⊆ f
  · have b : cone (insert f A) P = insert f (cone A P) := by
      ext e
      simp only [mem_cone,mem_insert]
      by_cases eq : e=f
      · subst e;simp [a]
      · simp [eq]
    rw [b,card_insert_of_notMem v,if_pos a]
  · have b : cone (insert f A) P = cone A P := by
      ext e
      simp only [mem_cone,mem_insert]
      by_cases eq : e=f
      · subst e;simp [a]
      · simp [eq]
    rw [b,if_neg a,add_zero]

def trade (A : Fam α) (e f : Finset α) := insert f (A.erase e)

theorem cone_trade (P : Finset α) (a : e ∈ A) (n : f ∉ A) :
    (cone (trade A e f) P).card + (if P ⊆ e then 1 else 0) =
    (cone A P).card + (if P ⊆ f then 1 else 0) := by
  have h := cone_add (A:=A.erase e) (f:=e) P (by simp)
  rw [insert_erase a] at h
  rw [trade,cone_add P (show f ∉ A.erase e from fun m => n (mem_erase.mp m).2)]
  omega

def Capped (A : Fam α) (k c : ℕ) :=
  ∀ P : Finset α, P.card=k → (cone A P).card ≤ c

structure Best (G A : Fam α) (k c : ℕ) : Prop where
  sub : A ⊆ G
  cap : Capped A k c
  opt : ∀ F ⊆ G, Capped F k c → (supp F).card ≤ (supp A).card

theorem pick (G : Fam α) (k c : ℕ) : ∃ A, Best G A k c := by
  classical
  let U := G.powerset.filter (fun F => Capped F k c)
  have a : (∅ : Fam α) ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun P _ => by simp [cone]⟩
  obtain ⟨A,p,z⟩ := U.exists_max_image (fun F => (supp F).card) ⟨∅,a⟩
  exact ⟨A,mem_powerset.mp (mem_filter.mp p).1,(mem_filter.mp p).2,
    fun F s t => z F (mem_filter.mpr ⟨mem_powerset.mpr s,t⟩)⟩

theorem not_edge (n : x ∉ supp A) (m : x ∈ f) : f ∉ A :=
  fun a => n (mem_support.mpr ⟨f,a,m⟩)

theorem Best.saturated (b : Best G A k c) (hc : 1≤c) (n : x ∉ supp A)
    (p : P.card=k) (m : insert x P ∈ G) : (cone A P).card=c := by
  have ne := not_edge n (mem_insert_self x P)
  apply le_antisymm (b.cap P p)
  by_contra! less
  have cap : Capped (insert (insert x P) A) k c := by
    intro Q q
    rw [cone_add Q ne]
    split
    next u =>
      by_cases t : x ∈ Q
      · rw [cone_one n t];omega
      · have s : Q ⊆ P := by
          intro z zm
          exact (mem_insert.mp (u zm)).resolve_left (fun h => t (h ▸ zm))
        have e := eq_of_subset_of_card_le s (by omega)
        rw [e];omega
    next => simpa using b.cap Q q
  have r := b.opt _ (insert_subset m b.sub) cap
  have incl : insert x (supp A) ⊆ supp (insert (insert x P) A) := by
    intro z h
    rcases mem_insert.mp h with rfl | a
    · exact mem_support.mpr ⟨_,mem_insert_self ..,mem_insert_self ..⟩
    · obtain ⟨e,v,w⟩ := mem_support.mp a
      exact mem_support.mpr ⟨e,mem_insert_of_mem v,w⟩
  have h := (card_le_card incl).trans r
  rw [card_insert_of_notMem n] at h
  omega

end Screening.Packing
