import TaggedSets
import SmallTrees

/-! A quotient labeling supplied with a spectrum proof gives names to the true components. These names agree with all six corners read in every area. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}

abbrev Readers (n m : ℕ) := Fin n → List (Fin m)

def inputs (G : Patches n m) (f : V → Fin m) (i : Fin n) :=
  (cells G i).flatMap (fun p => List.ofFn (fun d => f (corner p d)))

def SharedCheck (G : Patches n m) (f : V → Fin m) (Y : Readers n m) :=
  (∀ i, (Y i).Nodup) ∧
  ∀ i, (∀ x ∈ Y i, x ∈ inputs G f i ∧ ∃ j : Fin n, j≠i ∧ x ∈ inputs G f j) ∧
    ∀ j, j≠i → ∀ x ∈ inputs G f i, x ∈ inputs G f j → x ∈ Y i

theorem block_names (C : Coding D.A (Fin m) R.rel) (d : C.label=f) :
    ∃ h : D.Block → Fin m, Function.Injective h ∧ ∀ v ∈ D.U, h (D.lab v)=f v := by
  choose g r e u using fun b => D.coding.both b true
  have eq (b : D.Block) : D.lab (g b)=b := e b
  subst f
  refine ⟨fun b => C.label (g b),?_,?_⟩
  · intro x y a
    exact (eq x).symm.trans ((C.relabel D.coding (r x) (r y) a).trans (eq y))
  intro v p
  exact D.coding.relabel C (r _) p (eq _)

variable {G : Patches n m} {z : Fin n ≃ D.Area}
variable {φ : D.Block → Fin m}

theorem reads (e : ∀ i, (z i).val=(cells G i).toFinset)
    (a : ∀ v ∈ D.U, φ (D.lab v)=f v) {i : Fin n} {x : Fin m} :
    x ∈ inputs G f i ↔ ∃ b ∈ D.sites (z i), φ b=x := by
  rw [inputs,List.mem_flatMap]
  constructor
  · rintro ⟨p,h,l⟩
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp l
    have w := has_vertex (show p ∈ (z i).val by rw [e];exact List.mem_toFinset.mpr h) r
    exact ⟨_,D.atVertex w,a _ (D.site_sub _ w)⟩
  rintro ⟨b,y,rfl⟩
  obtain ⟨v,k,rfl⟩ := D.atSite.mp y
  rw [a v (D.site_sub _ k)]
  obtain ⟨p,t,w⟩ := mem_verts.mp k
  obtain ⟨r,rfl⟩ := mem_corners.mp w
  rw [e i] at t
  exact ⟨_,List.mem_toFinset.mp t,List.mem_ofFn.mpr ⟨r,rfl⟩⟩

end Hex.Honey.Books
