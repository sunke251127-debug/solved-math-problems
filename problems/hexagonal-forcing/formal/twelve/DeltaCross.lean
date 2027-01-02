import DeltaCrowd

/-! A larger proposed omitted reading must be paid for outside the smaller pair of principal branches. Two different omissions require at least 329 cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {M N Z : Multiset ℕ} {R : ℕ → ℕ}

def Outlay (h a b : ℕ) (R : ℕ → ℕ) (M : Multiset ℕ) :=
  ∀ m, 0<R (m+2) → m%35=0 → m ∉ M →
    (∀ z ∈ M, ¬Central z → h<m+z) → a+b+m+14≤h

def Located (h : ℕ) (R : ℕ → ℕ) (M Z : Multiset ℕ) :=
  ∃ a b, Band h a b M Z ∧ 0<R (a+2) ∧ Outlay h a b R M

theorem cross_bound (f : Band h a b M Z) (g : Band h c b N Z) (r : h%35=14)
    (w : a<c) (u : 0<R (c+2)) (v : Outlay h a b R M) : 329≤h := by
  obtain ⟨e,y⟩ := f.wider g r w
  have := v _ u g.grid e y
  have := f.min
  have := f.grid
  have := g.lt
  have := g.grid
  have := g.mark
  omega

theorem Located.unique (p : Located h R M Z) (q : Located h R N Z)
    (r : h%35=14) (u : h<329) : M=N := by
  obtain ⟨a,b,f,x,v⟩ := p
  obtain ⟨c,d,g,y,w⟩ := q
  have m := f.single d g.live (.inr g.mark)
  subst d
  rcases lt_trichotomy a c with l|l|l
  · exact False.elim (u.not_ge (cross_bound f g r l y v))
  · rw [f.restore,g.restore,l]
  exact False.elim (u.not_ge (cross_bound g f r l x w))

theorem band_of_restore (f : Remnant h 0 (X+Y) Z a b)
    (p : Triple h X) (q : Triple h Y) (u : 70≤a) (v : a%35=0) : Band h a b (X+Y) Z := by
  have e := f.restore
  have g (m : ℕ) (i : m ∈ a ::ₘ (h-a) ::ₘ Z) : m<h := by
    rw [← e] at i
    exact (Multiset.mem_add.mp i).elim (fun j => (p.bound _ j).2.1) (fun j => (q.bound _ j).2.1)
  have b := g a (by simp)
  have c := congrArg Multiset.card e
  have s := congrArg Multiset.sum e
  simp only [Multiset.card_add,Multiset.card_cons,p.size,q.size] at c
  simp only [Multiset.sum_add,Multiset.sum_cons,p.total,q.total] at s
  exact ⟨f,u,v,by omega,by omega,fun m j => g m (by simp [j])⟩

end Shores.Delta
end Hex.Honey
