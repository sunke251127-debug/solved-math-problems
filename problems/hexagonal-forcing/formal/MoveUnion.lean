import Reversible

/-! A shared bit remains reversible exactly when it is reversible
on both sides. This includes moves from inactive to active. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

def admissible (S : Finset D.Area) (s : D.Block → Bool) := ∀ i ∈ S, D.OnSites i s

theorem on_set (h : s ∈ D.forms S) :
    b ∈ D.movable S s ↔ b ∈ D.scope S ∧ D.admissible S (reverseAt b s) := by
  rw [D.can_move,D.in_forms]
  refine ⟨fun p => ⟨p.1,p.2.1⟩,fun p => ⟨p.1,p.2,?_⟩⟩
  intro x n
  rw [reverse_other (show x ≠ b from fun c => n (c.symm ▸ p.1))]
  exact (D.in_forms.mp h).2 x n

theorem local_move (h : s ∈ D.forms S) (e : Agrees (D.scope S) s g) :
    D.admissible S (reverseAt b g) ↔ (b ∈ D.scope S → b ∈ D.movable S s) := by
  have l (i) (m : i ∈ S) (x) (z : x ∈ D.sites i) :
      reverseAt b g x=reverseAt b s x := by
    specialize e x (D.in_scope.mpr ⟨i,m,z⟩)
    by_cases n : x=b
    · subst x;rw [reverse_eq,reverse_eq,e]
    rw [reverse_other n,reverse_other n,e]
  rw [D.on_set h]
  constructor
  · intro a v
    refine ⟨v,?_⟩
    intro i m x y z w
    rw [← l i m x y,← l i m z w]
    exact a i m _ y _ w
  intro a i m x y z w
  rw [l i m x y,l i m z w]
  by_cases n : b ∈ D.scope S
  · exact (a n).2 i m _ y _ w
  have nx : x ≠ b := fun u => n (u ▸ D.in_scope.mpr ⟨i,m,y⟩)
  have nz : z ≠ b := fun u => n (u ▸ D.in_scope.mpr ⟨i,m,w⟩)
  rw [reverse_other nx,reverse_other nz]
  exact (D.in_forms.mp h).1 i m _ y _ w

theorem move_union (m : i ∈ S) (w : D.ties S i={t}) (r : s ∈ D.forms (S.erase i))
    (a : g ∈ D.rows i) (e : g t.val=s t.val) :
    b ∈ D.movable S (D.uniteRow i (s,g)) ↔
      (b ∈ D.sites i ∨ b ∈ D.scope (S.erase i)) ∧
      (b ∈ D.sites i → b ∈ D.movable {i} g) ∧
      (b ∈ D.scope (S.erase i) → b ∈ D.movable (S.erase i) s) := by
  have eq : D.scope {i}=D.sites i := by simp [scope]
  have f := D.local_move (S:={i}) (b:=b) (g:=D.uniteRow i (s,g)) a
    (by rw [eq];exact fun x z => (D.unite_right _ _ _ _ z).symm)
  have h := D.local_move (b:=b) (g:=D.uniteRow i (s,g)) r
    (fun _ z => (D.unite_left w e _ z).symm)
  rw [eq] at f
  rw [D.on_set (D.unite_form m w r a e),D.scope_split m,mem_union,← f,← h]
  refine and_congr_right fun _ => ?_
  unfold admissible
  simp only [mem_singleton,forall_eq]
  refine ⟨fun u => ⟨u i m,fun j d => u j (mem_erase.mp d).2⟩,?_⟩
  rintro ⟨p,q⟩ j d
  by_cases n : j=i
  · exact n.symm ▸ p
  exact q j (mem_erase.mpr ⟨n,d⟩)

end Hex.Honey.World
