import StateFee
import OpenSums
import Mathlib.Algebra.Polynomial.Coeff

/-! Read coefficients on the maximum independent sets of the original graph. -/
namespace Hex.Honey.Charge
open Finset Polynomial
open scoped Classical
variable {P : Patch} {h : ℕ} {A : Finset Pt}
  {α : Type} {S : Finset α} {r : α → EndRow}
  {o : Pt} {f : α → State} {M : Finset (Pt × Pt)}

theorem Listing.correspond (l : Listing P S f) (p : Perfect P) (m : Named P M)
    (c : P.C=areaOf A) :
    Set.BijOn (fun x => selected M (f x)) ↑S ↑(maxima A) := by
  refine ⟨?_,?_,?_⟩
  · intro x a
    exact in_maxima.mpr (show Maximum (areaOf A) (selected M (f x)) by
      rw [← c];exact selected_max p m (l.legal _ a))
  · intro x a y b h
    exact l.one _ a _ b ((same_selected p m (l.legal _ a) (l.legal _ b)).mp h)
  · intro Y y
    have w : Maximum P.C Y := by rw [c]; exact in_maxima.mp y
    have u := truth_legal p m w
    obtain ⟨x,a,t⟩ := l.onto _ u
    exact ⟨x,a,((same_selected p m u (l.legal _ a)).mpr t).symm.trans (truth_selected p m w)⟩

theorem Record.read_mass (l : Record P o S f r) (d : Disk P.C h) (p : Perfect P)
    (c : P.C=areaOf A) : (maxima A).card=grand S r (1 : ℕ) := by
  obtain ⟨M,m⟩ := matchList d p
  have w := l.toListing.correspond p m c
  simp only [grand,one_pow,sum_const,smul_eq_mul,mul_one]
  exact (card_bij (fun x _ => selected M (f x)) (fun _ a => w.1 a)
    (fun _ a _ b => w.2.1 a b) (fun Y y => by obtain ⟨x,a,t⟩ := w.2.2 y; exact ⟨x,a,t⟩)).symm

theorem Record.read_bins (l : Record P o S f r) (d : Disk P.C h) (p : Perfect P)
    (c : P.C=areaOf A) (j : ℕ) :
    frequency A j=(grand S r (X : ℕ[X])).coeff j := by
  obtain ⟨M,m⟩ := matchList d p
  have w := l.toListing.correspond p m c
  have pin (x) (a : x ∈ S) := (l.price x a).price p m (l.legal _ a) c
  have t : (grand S r (X : ℕ[X])).coeff j=(S.filter (fun x => j=(r x).total)).card := by
    simp [grand,finset_sum_coeff,coeff_X_pow,sum_boole]
  rw [t,frequency,eq_comm]
  apply card_bij (fun x _ => selected M (f x))
  · intro x a
    obtain ⟨b,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨w.1 b,e.symm ▸ pin x b⟩
  · intro x a y b
    exact w.2.1 (mem_filter.mp a).1 (mem_filter.mp b).1
  intro Y y
  obtain ⟨y1,y2⟩ := mem_filter.mp y
  obtain ⟨x,a,e⟩ := w.2.2 y1
  obtain ⟨⟨T,t,u⟩,v⟩ := pin x a
  change selected M (f x)=Y at e
  rw [← e] at y2
  obtain ⟨⟨U,j1,j2⟩,j3⟩ := y2
  exact ⟨x,mem_filter.mpr ⟨a,le_antisymm ((j3 _ t).trans u.le) ((v _ j1).trans j2.le)⟩,e⟩

end Hex.Honey.Charge
