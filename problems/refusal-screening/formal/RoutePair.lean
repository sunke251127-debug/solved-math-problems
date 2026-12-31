import RouteRows

/-! Routes through two packed students. The only use of splicing
in the upper bound with a packing certificate is at the two ends. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

variable [DecidableEq σ]

theorem Rows.never (h : Rows D V P A B Z) (m : e ∈ A) (w : ι → Seat) :
    e ∉ pick V P w := fun a => h.out e m (pick_core _ a)

theorem Rows.solo (h : Rows D V P A B Z) (r : D.route a b c)
    (diff : ∀ d ∈ A, d ≠ e → a ≠ d ∧ b ≠ d ∧ c ≠ d)
    (skip : ∀ w : ι → Seat, w i = Z e i →
      a ∉ pick V P w ∧ b ∉ pick V P w ∧ c ∉ pick V P w) :
    Solo A B Z e i := by
  constructor
  · intro eq
    obtain ⟨u,v,w⟩ := skip B eq.symm
    exact (h.base r).elim u (fun t => t.elim v w)
  intro d m n eq
  obtain ⟨u,v,w⟩ := skip (Z d) eq
  obtain ⟨s,t,p⟩ := diff d m n
  exact (h.must m r s t p).elim u (fun q => q.elim v w)

theorem Rows.at_left (h : Rows D V P A B Z) (m : e ∈ A) (u : i ∈ V) (v : j ∈ V)
    (r : D.route e (P i middle) (P j right)) (mp : P i middle ∉ pick V P (Z e))
    (rp : P j right ∉ pick V P (Z e)) : Solo A B Z e i := by
  have q := D.join (h.pack.path i u) r
  have t := h.must m q (h.diff m u _) (h.diff m u _) (h.diff m v _)
  have a := (h.pack.at_slot u).mp (t.resolve_right (not_or.mpr ⟨mp,rp⟩))
  apply h.solo (D.join r (h.pack.path i u))
    (fun _ n b => ⟨Ne.symm b,h.diff n u _,h.diff n u _⟩)
  intro w p
  exact ⟨h.never m w,by simp [h.pack.at_slot u,p,a]⟩

theorem Rows.at_right (h : Rows D V P A B Z) (m : e ∈ A) (u : i ∈ V) (v : j ∈ V)
    (r : D.route (P i left) (P j middle) e) (lp : P i left ∉ pick V P (Z e))
    (mp : P j middle ∉ pick V P (Z e)) : Solo A B Z e j := by
  have q := D.join r (h.pack.path j v)
  have t := h.must m q (h.diff m u _) (h.diff m v _) (h.diff m v _)
  have a := (h.pack.at_slot v).mp ((t.resolve_left lp).resolve_left mp)
  apply h.solo (D.join (h.pack.path j v) r)
    (fun _ n b => ⟨h.diff n v _,h.diff n v _,Ne.symm b⟩)
  intro w p
  simp [h.pack.at_slot v,p,a,h.never m w]

theorem Rows.at_middle (h : Rows D V P A B Z) (m : e ∈ A) (u : i ∈ V) (v : j ∈ V)
    (r : D.route (P i left) e (P j right)) (lp : P i left ∉ pick V P (Z e))
    (rp : P j right ∉ pick V P (Z e)) :
    Solo A B Z e i ∨ PairRow A B Z e i j := by
  rw [h.pack.at_slot u] at lp
  rw [h.pack.at_slot v] at rp
  by_cases eq : i = j
  · subst j
    left
    apply h.solo r (fun _ n b => ⟨h.diff n u _,Ne.symm b,h.diff n u _⟩)
    intro w p
    simp [h.pack.at_slot u,p,h.never m w,lp,rp]
  refine .inr ⟨eq,lp,rp,?_,?_⟩
  · have c := h.base r
    simpa only [Pass,h.pack.at_slot u,h.pack.at_slot v,h.never m B,false_or] using c
  intro d n b
  have c := h.must n r (h.diff n u _) (Ne.symm b) (h.diff n v _)
  simpa only [Pass,h.pack.at_slot u,h.pack.at_slot v,h.never m (Z d),false_or] using c

end Screening.Layers
