import SeatRows

/-! Propagation along walks forces each nontrivial component
to choose between two constant rows. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}
variable {A U : Finset σ} {Z : σ → ι → Seat} {B : ι → Seat} {i j k : ι}
open Seat

def Follows (E : Finset σ) (f g : σ → ι) (w : ι → Seat) :=
  ∀ e ∈ E, Pass w (f e) (g e)

variable {w : ι → Seat}

theorem Follows.push (h : Follows E f g w) (p : Walk E f g i j)
    (n : i ≠ j) (m : w i ≠ left) : w j = right := by
  have c : ∀ e ∈ E, (f e = i ∨ w (f e) = right) → (g e = i ∨ w (g e) = right) := by
    intro e me u
    apply Or.inr
    apply (h e me).resolve_left
    rcases u with u|u
    · rwa [u]
    simp [u]
  exact (p (fun j => j = i ∨ w j = right) c (Or.inl rfl)).resolve_left (Ne.symm n)

theorem Follows.tie (h : Follows E f g w) (t : Tied E f g i j) (n : i ≠ j) :
    w i = w j ∧ (w i = left ∨ w i = right) := by
  by_cases a : w i = left
  · have b : w j = left := by
      by_contra v
      have q := h.push t.2 (Ne.symm n) v
      simp [a] at q
    exact ⟨a.trans b.symm,Or.inl a⟩
  have b := h.push t.1 n a
  have c := h.push t.2 (Ne.symm n) (by simp [b])
  exact ⟨c.trans b.symm,Or.inr c⟩

theorem Solo.tied (he : e ∈ A) (p : Solo A B Z e i) (q : Solo A B Z d j)
    (t : Tied E f g i j) (n : i ≠ j)
    (b : Follows E f g B) (u : Follows E f g (Z e)) (v : Follows E f g (Z d)) : e = d := by
  by_contra ne
  obtain ⟨base,w⟩ := b.tie t n
  obtain ⟨c,x⟩ := u.tie t n
  obtain ⟨a,y⟩ := v.tie t n
  have pq := p.1
  have qq := q.1
  have nq := q.2 e he ne
  rw [← c,← a] at nq
  rw [← a,← base] at qq
  rcases w with w|w <;> rcases x with x|x <;> rcases y with y|y <;>
    simp [w,x,y] at pq qq nq

def ArcRows (A E : Finset σ) (B : ι → Seat) (Z : σ → ι → Seat) (f g : σ → ι) :=
  ∀ e ∈ E, PairRow A B Z e (f e) (g e)

theorem ArcRows.base (h : ArcRows A E B Z f g) :
    Follows E f g B := fun e he => (h e he).base

theorem ArcRows.rest (h : ArcRows A E B Z f g) (m : d ∈ A) (n : d ∉ E) :
    Follows E f g (Z d) := fun e he => (h e he).other d m (fun a => n (a.symm ▸ he))

theorem ArcRows.needed [DecidableEq σ] (h : ArcRows A E B Z f g) (s : E ⊆ A) :
    Needed E f g := by
  intro e he p
  have u := h e he
  let P := fun i => Z e i ≠ left ∧ i ≠ g e
  have c : ∀ d ∈ E.erase e, P (f d) → P (g d) := by
    intro d m v
    obtain ⟨n,md⟩ := mem_erase.mp m
    have r := ((h d md).other e (s he) (Ne.symm n)).resolve_left v.1
    exact ⟨by simp [r],fun eq => u.dst (eq ▸ r)⟩
  exact (p P c ⟨u.src,u.diff⟩).2 rfl

theorem ArcRows.unary [DecidableEq ι] [DecidableEq σ] {r : ι → ι} {l : σ → ι}
    (h : ArcRows A E B Z f g) (roots : Roots E V f g r)
    (sub : U ⊆ A) (dis : ∀ d ∈ U, d ∉ E) (loc : ∀ d ∈ U, l d ∈ V)
    (sol : ∀ d ∈ U, Solo A B Z d (l d))
    (big : ∀ i ∈ V, 2 < (changes A B Z i).card) :
    U.card ≤ (V.image r).card := by
  refine card_le_card_of_injOn (fun e => r (l e)) ?_ ?_
  · intro e m
    exact mem_image_of_mem r (loc e m)
  intro e me d md eq
  have v := (roots.iff (loc e me) (loc d md)).mp eq
  by_cases a : l e = l d
  · have q := sol d md
    rw [← a] at q
    exact (sol e me).single (sub me) q (big _ (loc e me))
  exact (sol e me).tied (sub me) (sol d md) v a h.base
    (h.rest (sub me) (dis e me)) (h.rest (sub md) (dis d md))

end Screening.Layers
