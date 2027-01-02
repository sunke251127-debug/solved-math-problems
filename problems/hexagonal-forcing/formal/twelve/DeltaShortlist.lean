import DeltaDecode

/-! In the four-entry case, fix any one entry. Its partner is one of just three remaining entries. Each pair determines the missing third value. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
def finish (h : ℕ) (X : Multiset ℕ) : Multiset ℕ := (h+h-X.sum) ::ₘ X

theorem restore (p : Triple h (a ::ₘ X)) : finish h X=a ::ₘ X := by
  have e := p.total
  rw [Multiset.sum_cons] at e
  rw [finish,show h+h-X.sum=a by omega]

def guesses (h m : ℕ) (Z : Multiset ℕ) : Finset (Multiset (Multiset ℕ)) :=
  Z.toFinset.image (fun u => {finish h {m,u},finish h (Z.erase u)})

theorem inside {Z : Multiset ℕ} (i : m ∈ U) (l : U.card=2) (e : m ::ₘ Z=U+V) :
    ({finish h U,finish h V} : Multiset (Multiset ℕ)) ∈ guesses h m Z := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem i
  rw [Multiset.card_cons] at l
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show L.card=1 by omega)
  rw [Multiset.cons_add] at e
  have t : Z={x}+V := (Multiset.cons_inj_right m).mp e
  rw [t,Multiset.singleton_add]
  refine mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr (by simp),?_⟩
  rw [Multiset.erase_cons_head]
  rfl

theorem reconstruct {Z : Multiset ℕ} (p : Triple h X) (q : Triple h Y)
    (w : Torn h X Y (m ::ₘ Z)) :
    ({X,Y} : Multiset (Multiset ℕ)) ∈ guesses h m Z := by
  obtain ⟨x,y,U,V,_,rfl,rfl,u,v,e⟩ := w
  rw [← restore p,← restore q]
  have b : m ∈ U+V := e ▸ Multiset.mem_cons_self m Z
  rcases Multiset.mem_add.mp b with f|f
  · exact inside f u e
  rw [Multiset.pair_comm]
  exact inside f v (e.trans (add_comm ..))

theorem small_guesses {Z : Multiset ℕ} (v : Z.card=3) :
    (guesses h m Z).card≤3 := by
  unfold guesses
  exact card_image_le.trans (Z.toFinset_card_le.trans v.le)

end Shores.Delta
end Hex.Honey
