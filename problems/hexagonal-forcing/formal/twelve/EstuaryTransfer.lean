import TreeRecovery

/-! Weighted tree equality transports every labeling of its regions. It is independent of the indexing used to exhibit equality. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

variable {v : List ℕ}

def retag (f : ℕ → ℕ) (s : Stub) : Stub := s.map fun p => (f p.1,p.2)

theorem retagged (P : Numbering D w) (R : Numbering D v) (f : ℕ → ℕ)
    (a : ∀ i, R.idx i=f (P.idx i)) : actualBook R=(actualBook P).map (retag f) := by
  rw [actualBook,actualBook,Multiset.map_map]
  have e : record R=retag f ∘ record P := by
    funext t
    rw [Function.comp_apply,retag,record,record,Multiset.map_map]
    simp only [a,Function.comp_def]
  rw [e]

theorem retitle (b : CommonTree D E) (p : Realizes D x) : Realizes E x := by
  obtain ⟨w,P,Q,d⟩ := b
  obtain ⟨R,g⟩ := p
  let f (j : ℕ) := if h : ∃ i, P.idx i=j then R.idx h.choose else 0
  have q (i) : R.idx i=f (P.idx i) := by
    have e : ∃ u, P.idx u=P.idx i := ⟨i,rfl⟩
    rw [show f (P.idx i)=R.idx e.choose by simp only [f,dif_pos e],P.inj e.choose_spec]
  choose z a using fun j => P.full (Q.idx j) (Q.loc j)
  have l (j) : R.idx (z j)=f (Q.idx j) := by rw [q,a]
  let S : Numbering E x.1 := {
    idx := fun j => R.idx (z j)
    inj := by
      intro i j e
      apply Q.inj
      rw [← a,← a j,R.inj e]
    loc := fun j => R.loc (z j)
    full := by
      intro j h
      obtain ⟨i,t⟩ := R.full j h
      obtain ⟨u,k⟩ := Q.full _ (P.loc i)
      exact ⟨u,by rw [P.inj ((a u).trans k),t]⟩
    cell := by
      intro j
      rw [R.cell,← P.cell,a,Q.cell]
  }
  refine ⟨S,?_⟩
  rw [g,retagged P R f q,d]
  exact (retagged Q S f l).symm

theorem share (p : Realizes D x) (q : Realizes E x) : CommonTree D E := by
  obtain ⟨P,u⟩ := p
  obtain ⟨Q,v⟩ := q
  exact ⟨_,P,Q,u.symm.trans v⟩

end Estuary

end Hex.Honey.Books
