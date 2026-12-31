import RoutePack

/-! Recover the base row and the single-exception rows of cuts. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

variable [DecidableEq σ]

structure Rows (D : Net σ) (V : Finset ι) (P : ι → Seat → σ)
    (A : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat) : Prop where
  pack : Pack D V P
  out : ∀ e ∈ A, e ∉ core V P
  base : Blocks D (pick V P B)
  withRow : ∀ e ∈ A, Blocks D (insert e (pick V P (Z e)))
  without : ∀ e ∈ A, ¬Blocks D (pick V P (Z e))

theorem Pack.row (p : Pack D V P) (h : Pivotal D (V.card+1) e) (out : e ∉ core V P) :
    ∃ w, Blocks D (insert e (pick V P w)) ∧ ¬Blocks D (pick V P w) := by
  obtain ⟨N,m,t,k,em⟩ := h.witness
  obtain ⟨w,s⟩ := p.extract t
  have n : e ∉ pick V P w := fun v => out (pick_core w v)
  have eq := eq_of_subset_of_card_le (insert_subset em s) (by
    rw [card_insert_of_notMem n,p.size]
    exact m)
  refine ⟨w,eq.symm ▸ t,?_⟩
  rw [← eq,erase_insert n] at k
  exact k

theorem Pack.rows (p : Pack D V P) (t : Blocks D T) (b : T.card ≤ V.card)
    (h : ∀ e ∈ A, Pivotal D (V.card+1) e) (a : ∀ e ∈ A, e ∉ core V P) :
    ∃ B Z, Rows D V P A B Z := by
  letI : Nonempty (ι → Seat) := ⟨fun _ => left⟩
  obtain ⟨B,eq⟩ := p.fit t b
  have u (e) (m : e ∈ A) := p.row (h e m) (a e m)
  choose! Z ins out using u
  exact ⟨B,Z,p,a,eq.symm ▸ t,ins,out⟩

theorem Rows.avoid (h : Rows D V P A B Z) (m : e ∈ A) (r : D.route a b c)
    (u : a ∉ pick V P (Z e)) (v : b ∉ pick V P (Z e)) (w : c ∉ pick V P (Z e)) :
    a = e ∨ b = e ∨ c = e := by
  have n := h.withRow e m r
  simpa only [mem_insert,u,v,w,or_false] using n

theorem Rows.must (h : Rows D V P A B Z) (m : d ∈ A) (r : D.route a b c)
    (u : a ≠ d) (v : b ≠ d) (w : c ≠ d) :
    a ∈ pick V P (Z d) ∨ b ∈ pick V P (Z d) ∨ c ∈ pick V P (Z d) := by
  simpa only [mem_insert,u,v,w,false_or] using h.withRow d m r

theorem Rows.diff (h : Rows D V P A B Z) (m : d ∈ A) (u : i ∈ V) (l : Seat) :
    P i l ≠ d := fun eq => h.out d m (eq ▸ in_core u l)

theorem Rows.sparse (h : Rows D V P A B Z) (m : i ∈ V)
    (base : b = P i (B i)) (missed : b ∉ pick V P (Z e))
    (u : a ∉ core V P) (v : c ∉ core V P)
    (force : ∀ d ∈ A, a ∈ insert d (pick V P (Z d)) ∨
      b ∈ insert d (pick V P (Z d)) ∨ c ∈ insert d (pick V P (Z d))) :
    Z e i ≠ B i ∧ (changes A B Z i).card ≤ 2 := by
  refine ⟨fun eq => missed (base.symm ▸ (h.pack.at_slot m).mpr eq),?_⟩
  have sub : changes A B Z i ⊆ {a,c} := by
    intro d md
    obtain ⟨k,n⟩ := mem_filter.mp md
    have nb : b ∉ insert d (pick V P (Z d)) := by
      rw [base,mem_insert,h.pack.at_slot m]
      exact not_or.mpr ⟨h.diff k m _,n⟩
    rcases force d k with f|f|f
    · have eq := (mem_insert.mp f).resolve_right (fun t => u (pick_core _ t))
      exact mem_insert.mpr (Or.inl eq.symm)
    · exact (nb f).elim
    have eq := (mem_insert.mp f).resolve_right (fun t => v (pick_core _ t))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr eq.symm))
  exact (card_le_card sub).trans ((card_insert_le a {c}).trans (by simp))

end Screening.Layers
