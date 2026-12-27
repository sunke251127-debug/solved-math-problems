import TreeBags

/-! A nonempty subtree has a highest node. Choose a deepest such
node in a finite family; it belongs to every intersecting neighbour. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {F : Finset δ} {S : Finset γ} {H : Net γ δ} {R : Rooted γ}
variable {x y z : γ} {p q : γ → Prop}

def Lowest (R : Rooted γ) (S : Finset γ) (p : γ → Prop) (x : γ) :=
  x ∈ S ∧ p x ∧ ∀ y ∈ S, p y → R.height x ≤ R.height y

def Follows (H : Net γ δ) (F : Finset δ) (R : Rooted γ) :=
  ∀ e ∈ F, R.parent (H.left e)=H.right e ∨ R.parent (H.right e)=H.left e

inductive Rising (R : Rooted γ) (S : Finset γ) (p : γ → Prop) (x : γ) : γ → Prop where
  | base : Rising R S p x x
  | step {z} : R.parent z ≠ z → R.parent z ∈ S → p (R.parent z) →
      Rising R S p x (R.parent z) → Rising R S p x z

theorem Subtree.rising (h : H.Good S F) (r : H.Follows F R)
    (c : H.Subtree S F p) (a : Lowest R S p x) (m : z ∈ S) (b : p z) :
    Rising R S p x z := by
  have go (u v : γ) (ne : u ≠ v) (eq : R.parent u=v) (mv : v ∈ S) (pv : p v) :
      Rising R S p x u ↔ Rising R S p x v := by
    have d : R.parent u ≠ u := eq ▸ ne.symm
    constructor
    · intro o
      cases o with
      | base =>
        have t := R.descent _ d
        rw [eq] at t
        exact (Nat.not_lt_of_le (a.2.2 _ mv pv) t).elim
      | step _ _ _ ih => exact eq ▸ ih
    intro g
    exact .step d (eq.symm ▸ mv) (eq.symm ▸ pv) (eq.symm ▸ g)
  apply c _ _ x a.1 a.2.1 Rising.base z m b
  intro e me l j
  obtain ⟨u,v,w⟩ := h.sub e me
  rcases r e me with d|d
  · exact go _ _ w d v j
  exact (go _ _ w.symm d u l).symm

theorem Subtree.share (h : H.Good S F) (r : H.Follows F R)
    (c : H.Subtree S F p) (d : H.Subtree S F q)
    (a : Lowest R S p x) (b : Lowest R S q y) (le : R.height y ≤ R.height x)
    (m : z ∈ S) (u : p z) (v : q z) : q x := by
  induction z using WellFounded.induction (measure R.height).wf with
  | h z ih =>
    cases c.rising h r a m u with
    | base => exact v
    | step ne mz pz _ =>
      have small := R.descent z ne
      cases d.rising h r b m v with
      | base => exact (Nat.not_lt_of_le (le.trans (a.2.2 _ mz pz)) small).elim
      | step _ _ qz _ => exact ih _ small mz pz qz

theorem deepest {ι : Type} [Fintype ι] [Nonempty ι]
    (h : H.Good S F) (z : F.card+1=S.card) (f : ι → γ → Prop)
    (c : ∀ i, H.Subtree S F (f i)) (m : ∀ i, ∃ x ∈ S, f i x) :
    ∃ i x, x ∈ S ∧ f i x ∧ ∀ j, (∃ y ∈ S, f i y ∧ f j y) → f j x := by
  obtain ⟨w,b⟩ := card_pos.mp (show 0<S.card by omega)
  obtain ⟨R,r⟩ := root_exists h.conn b z
  have tops (i) : ∃ x, Lowest R S (f i) x := by
    obtain ⟨u,mu,fu⟩ := m i
    obtain ⟨x,t,k⟩ := exists_min_image (S.filter (f i)) R.height
      ⟨u,mem_filter.mpr ⟨mu,fu⟩⟩
    exact ⟨x,(mem_filter.mp t).1,(mem_filter.mp t).2,fun y a d => k _ (mem_filter.mpr ⟨a,d⟩)⟩
  choose t top using tops
  obtain ⟨i,_,big⟩ := exists_max_image univ (fun i => R.height (t i)) univ_nonempty
  refine ⟨i,t i,(top i).1,(top i).2.1,?_⟩
  rintro j ⟨y,a,d,e⟩
  exact (c i).share h r (c j) (top i) (top j) (big j (mem_univ _)) a d e

end Net
end Hex
