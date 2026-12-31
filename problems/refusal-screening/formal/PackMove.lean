import PackCore

/-! A legal exchange only toggles the entering and leaving degrees
between zero and one. Faces of high-degree vertices keep their counts. -/
namespace Screening.Packing
open Finset Screening.Pairs Screening.Hits
variable {α : Type} [LinearOrder α] {G A : Fam α} {P : Finset α}
  {x y : α} {k c : ℕ}

def shift (A : Fam α) (P : Finset α) (x y : α) :=
  trade A (insert y P) (insert x P)

theorem shift_support {y : α} {P : Finset α} :
    insert x ((supp A).erase y) ⊆ supp (shift A P x y) := by
  intro z h
  rcases mem_insert.mp h with rfl | h
  · exact mem_support.mpr ⟨insert _ _,mem_insert_self ..,mem_insert_self ..⟩
  obtain ⟨n,m⟩ := mem_erase.mp h
  obtain ⟨e,p,q⟩ := mem_support.mp m
  by_cases eq : e=insert y P
  · subst e
    have v := (mem_insert.mp q).resolve_left n
    exact mem_support.mpr ⟨_,mem_insert_self ..,mem_insert_of_mem v⟩
  · exact mem_support.mpr ⟨_,mem_insert_of_mem (mem_erase.mpr ⟨eq,p⟩),q⟩

structure Step (G A : Fam α) (P : Finset α) (x y : α) (k : ℕ) : Prop where
  size : P.card=k
  inside : insert y P ∈ A
  fresh : x ∉ supp A
  edge : insert x P ∈ G
  point : y ∉ P

theorem Step.card (a : Step G A P x y k) :
    (insert x ((supp A).erase y)).card = (supp A).card := by
  have n : x ∉ (supp A).erase y := fun m => a.fresh (mem_erase.mp m).2
  rw [card_insert_of_notMem n]
  exact card_erase_add_one (mem_support.mpr ⟨_,a.inside,mem_insert_self ..⟩)

theorem Step.admissible (a : Step G A P x y k) (b : Best G A k c) (hc : 1≤c) :
    Capped (shift A P x y) k c := by
  intro Q q
  have s := b.cap Q q
  have h := cone_trade Q a.inside (not_edge a.fresh (mem_insert_self x P))
  unfold shift
  by_cases new : Q ⊆ insert x P
  · rw [if_pos new] at h
    by_cases u : x ∈ Q
    · rw [cone_one a.fresh u] at h
      omega
    · have r : Q ⊆ insert y P := by
        intro z zq
        exact mem_insert_of_mem ((mem_insert.mp (new zq)).resolve_left (fun e => u (e ▸ zq)))
      rw [if_pos r] at h
      omega
  · rw [if_neg new] at h
    omega

theorem Step.move (a : Step G A P x y k) (b : Best G A k c) (hc : 1≤c) :
    Best G (shift A P x y) k c ∧ y ∉ supp (shift A P x y) := by
  have sub : shift A P x y ⊆ G :=
    insert_subset a.edge ((erase_subset _ _).trans b.sub)
  have cap := a.admissible b hc
  have l := b.opt _ sub cap
  have i := shift_support (A:=A) (P:=P) (x:=x) (y:=y)
  have eq := eq_of_subset_of_card_le i (l.trans a.card.ge)
  constructor
  · refine ⟨sub,cap,fun F s t => ?_⟩
    rw [←eq,a.card]
    exact b.opt F s t
  · rw [←eq]
    intro v
    have u := (mem_insert.mp v).resolve_right (by simp)
    exact a.fresh (u ▸ (mem_support.mpr ⟨_,a.inside,mem_insert_self ..⟩))

theorem Step.drift (a : Step G A P x y k) (Q : Finset α) (u : x ∉ Q) (v : y ∉ Q) :
    (cone (shift A P x y) Q).card=(cone A Q).card := by
  have n := not_edge a.fresh (mem_insert_self x P)
  have h := cone_trade Q a.inside n
  have eq : Q ⊆ insert y P ↔ Q ⊆ insert x P := by
    constructor
    · intro s z m
      exact mem_insert_of_mem ((mem_insert.mp (s m)).resolve_left (fun e => v (e ▸ m)))
    · intro s z m
      exact mem_insert_of_mem ((mem_insert.mp (s m)).resolve_left (fun e => u (e ▸ m)))
  simp only [eq] at h
  exact Nat.add_right_cancel h

theorem Step.drops (a : Step G A P x y k) (b : Best G A k c) (hc : 1≤c) :
    degree A y=1 := by
  have n := not_edge a.fresh (mem_insert_self x P)
  have h := cone_trade {y} a.inside n
  have old : ({y} : Finset α) ⊆ insert y P := singleton_subset_iff.mpr (mem_insert_self ..)
  have new : ¬({y} : Finset α) ⊆ insert x P := by
    intro s
    have eq := (mem_insert.mp (singleton_subset_iff.mp s)).resolve_right a.point
    exact a.fresh (eq ▸ (mem_support.mpr ⟨_,a.inside,mem_insert_self ..⟩))
  rw [if_pos old,if_neg new] at h
  have z := out_zero (a.move b hc).2
  unfold degree shift at *
  omega

theorem Step.stable (a : Step G A P x y k) (b : Best G A k c) (hc : 1≤c) (z : α) :
    2≤degree (shift A P x y) z ↔ 2≤degree A z := by
  by_cases u : x=z
  · subst z
    have h := cone_trade {x} a.inside (not_edge a.fresh (mem_insert_self x P))
    rw [cone_one a.fresh (mem_singleton_self _)] at h
    rw [out_zero a.fresh]
    unfold degree shift
    rw [if_pos (singleton_subset_iff.mpr (mem_insert_self x P))] at h
    omega
  by_cases v : y=z
  · subst z
    rw [a.drops b hc,out_zero (a.move b hc).2]
    decide
  unfold degree
  rw [a.drift _ (by simpa using u) (by simpa using v)]

end Screening.Packing
