import Multiplicity
import LocalPalette

/-! Convert elimination from both ends into two disjoint spectral
catalogues. Noncongruence is global, including across the two bands. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ} {S T Z : Stock} {v : List ℤ}
variable {A : Finset Pt} {u : List ℤ} {f g : ℕ → ℕ}

structure TwoBands (k : ℕ) (S T : Stock) (f g : ℕ → ℕ) (n m : ℕ) : Prop where
  all : JointCatalogue (S++T) k (n+m)
  different : f ≠ g
  left : ∀ A, Within S A ↔ JointOptimal A k ∧ frequency A=f
  right : ∀ A, Within T A ↔ JointOptimal A k ∧ frequency A=g
  numbers : jointMultiplicity k f=n ∧ jointMultiplicity k g=m

theorem two_bands (x : IdentifiesList S v k) (y : IdentifiesList T u k)
    (d : (v++u).Nodup) (sx : v.length=n) (sy : u.length=m) (p : 1≤k)
    (l : Less (J k) S) (r : Less (J k) T) (ne : f≠g)
    (h : ∀ A, JointOptimal A k → Within S A ∧ frequency A=f ∨ Within T A ∧ frequency A=g) :
    TwoBands k S T f g n m := by
  have all : JointCatalogue (S++T) k (n+m) :=
    (x.add y).joint d (by rw [List.length_append,sx,sy]) p (l.add r) fun A a =>
      within_union.mpr ((h A a).imp And.left And.left)
  obtain ⟨a,b,c⟩ := List.nodup_append.mp d
  have sep {A} (u : Within S A) (v : Within T A) : False :=
    c _ (x.contains u) _ (y.contains v) rfl
  have first (A) : Within S A ↔ JointOptimal A k ∧ frequency A=f := by
    constructor
    · intro u
      have z := all.covers.mp (within_union.mpr (.inl u))
      exact ⟨z,((h A z).resolve_right fun t => sep u t.1).2⟩
    rintro ⟨z,e⟩
    exact ((h A z).resolve_right fun t => ne (e.symm.trans t.2)).1
  have second (A) : Within T A ↔ JointOptimal A k ∧ frequency A=g := by
    constructor
    · intro v
      have z := all.covers.mp (within_union.mpr (.inr v))
      exact ⟨z,((h A z).resolve_left fun t => sep t.1 v).2⟩
    rintro ⟨z,e⟩
    exact ((h A z).resolve_left fun t => ne (t.2.symm.trans e)).1
  exact ⟨all,ne,first,second,x.count_band a sx first,y.count_band b sy second⟩

theorem TwoBands.spectra (z : TwoBands k S T f g n m) (h : JointOptimal A k) :
    frequency A=f ∨ frequency A=g := by
  rcases within_union.mp (z.all.covers.mpr h) with w|w
  · exact .inl ((z.left A).mp w).2
  exact .inr ((z.right A).mp w).2

end Hex.Honey.Grow
