import ReadBins
import Period

/-! Every step with this local table has the same effect on every
prefix, even when successive tiles use different cell arrangements. -/
namespace Hex.Honey.Charge
open Polynomial

def OpenLaw (P : Patch) (r n : ℕ) : Prop :=
  ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → EndRow), Record P 0 S f v ∧
    ∀ {R : Type} [CommSemiring R] (z : R) (o : Mode),
      subtotal S v o z=openAt (2+r+4*n) (after r z n) z o

def CycleLaw (P : Patch) (o : Pt) : Prop :=
  ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → BlockRow), Transfer P 0 o S f v ∧
    ∀ {R : Type} [CommSemiring R] (z : R) (i j : Mode),
      channel S v i j z=block z i j

noncomputable def full (r n : ℕ) (z : ℕ[X]) := z^(3+r+4*n)*Q r n z

structure ClosedLaw (A : Finset Pt) (r n : ℕ) : Prop where
  mass : (maxima A).card=Q r n (1:ℕ)
  bins : ∀ j, frequency A j=(full r n X).coeff j

variable {P U : Patch} {o : Pt} {r n h : ℕ} {A : Finset Pt}

theorem OpenLaw.advance (l : OpenLaw P r n) (w : CycleLaw U o)
    (p : Perfect P) (u : Perfect U) (s : Seam P U 0) (e : U.M o o) :
    OpenLaw (relocate (-o) (paste P U)) r (n+1) := by
  obtain ⟨α,S,f,v,a,b⟩ := l
  obtain ⟨β,T,g,t,c,d⟩ := w
  refine ⟨_,_,_,_,(a.join c p u s e).at_origin,?_⟩
  intro R _ z j
  rw [feed,b,b,b,d,d,d,reduce_modes,after,show 2+r+4*(n+1)=2+r+4*n+4 by omega]

theorem OpenLaw.close (l : OpenLaw P r n) (d : Disk P.C h) (p : Perfect P)
    (c : P.C=areaOf A) : ClosedLaw A r n := by
  obtain ⟨α,S,f,v,a,b⟩ := l
  have e {R : Type} [CommSemiring R] (z : R) : grand S v z=z^(3+r+4*n)*Q r n z := by
    rw [close_out,b,b,b,reduce_end,show 2+r+4*n+1=3+r+4*n by omega]
    rfl
  refine ⟨?_,fun j => ?_⟩
  · simp [a.read_mass d p c,e]
  rw [a.read_bins d p c,e,full]

end Hex.Honey.Charge
