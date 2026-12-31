import OutpostLeaves

/-! Record the entire residual mass at a single port. In addition to testing a missing width itself we use the opposite width. This distinguishes an extra binary occurrence from the visible central occurrence of the same number. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {M N Z W : Multiset ℕ} {R : ℕ → ℕ}

def Opposite (h a b : ℕ) (R : ℕ → ℕ) (M : Multiset ℕ) :=
  ∀ m, 0<m → m<h → 0<R (h-m+2) → m%35=0 → h-m ∉ M →
    (∀ z ∈ M, ¬Central z → h<m+z) → a+b+m+14≤h

structure Rail (h a b : ℕ) (R : ℕ → ℕ) (M Z : Multiset ℕ) : Prop
    extends Band h a b M Z where
  room : a+b+14≤h
  parts : Leaves h a b Z
  used : 0<R (a+2)
  cost : Outlay h a b R M
  echo : Opposite h a b R M
  spare : a+b+14<h → 0<R (a+b+14+2)

def Passage (h : ℕ) (R : ℕ → ℕ) (M Z : Multiset ℕ) :=
  ∃ a b, Rail h a b R M Z

theorem Rail.leftover (f : Rail h a b R M Z) (g : Rail h c b R N Z)
    (r : h%35=14) (e : a<c) : a+b+c+14≤h := by
  obtain ⟨u,v⟩ := f.wider g.toBand r e
  exact f.cost c g.used g.grid u v

theorem Rail.beyond (f : Rail h a b R M Z) (g : Rail h c b R N Z)
    (r : h%35=14) (e : a<c) (l : c<m) :
    ∀ z ∈ N, ¬Central z → h<m+z := by
  have v := (f.wider g.toBand r e).2
  intro z k y
  rw [g.restore] at k
  rcases Multiset.mem_cons.mp k with k|k
  · exact False.elim (y (.inr (k.symm ▸ g.grid)))
  rcases Multiset.mem_cons.mp k with k|k
  · omega
  have := v z (by rw [f.restore];simp [k]) y
  omega

theorem Rail.balance (f : Rail h a b R M Z) (g : Rail h c b R N Z)
    (r : h%35=14) (e : a<c) : a+b+c+14=h := by
  have low := f.leftover g r e
  by_contra! d
  let m := h-(a+b+14)
  have l : c<m := by unfold m;omega
  have u := f.spare (by omega)
  have w : h-m=a+b+14 := by unfold m;omega
  rw [← w] at u
  have q := f.grid
  have v := f.mark
  have o := f.beyond g r e l
  have y : ¬Central (h-m) := by unfold Central;omega
  have i : h-m ∉ N := fun j => by have := o _ j y;omega
  have := g.echo m (by omega) (by omega) u (by omega) i o
  omega

theorem Rail.switch (f : Rail h a b R M Z) (g : Rail h c d R N Z)
    (r : h%35=14) (n : M≠N) :
    d=b ∧ a+b+c+14=h := by
  have w := f.single d g.live (.inr g.mark)
  subst d
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy a c with x|x|x
  · exact f.balance g r x
  · exact False.elim (n (by rw [f.restore,g.restore,x]))
  have := g.balance f r x
  omega

end Shores.Delta
end Hex.Honey
