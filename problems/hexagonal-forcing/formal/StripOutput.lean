import StripLaw

/-! Read a record on a cell set, before and after extension. -/
namespace Hex.Honey.Charge
open Polynomial Finset

structure Output (A : Finset Pt) (h k : ℕ) (mass : ℕ) (poly : ℕ[X]) : Prop where
  card : A.card=h
  hex : Hexagonal A
  pm : HasPerfect A
  level : forcing A=k
  size : (maxima A).card=mass
  bins : ∀ j, frequency A j=poly.coeff j

variable {P : Patch} {k h t : ℕ} {A : Finset Pt}
    {α : Type} {S : Finset α} {lab : α → State} {v : α → EndRow}

theorem physical (d : Disk P.C h) (p : Perfect P) :
    ∃ A : Finset Pt, P.C=areaOf A ∧ A.card=h ∧ Hexagonal A ∧ HasPerfect A := by
  obtain ⟨A,c,e,a⟩ := d.flat
  refine ⟨A,e,c,flat_iff_holeFree.mp a,P.M,?_⟩
  change Perfect ⟨areaOf A,P.M⟩
  rw [show areaOf A=P.C from e.symm]
  exact p

theorem Record.render (l : Record P 0 S lab v) (a : Attained P h k) :
    ∃ A, Output A h k (grand S v (1:ℕ)) (grand S v X) := by
  obtain ⟨A,e,c,b,g⟩ := physical a.disk a.pm
  have y (i) := a.threshold i
  simp only [e] at y
  exact ⟨A,c,b,g,le_antisymm ((witness_iff A _).mp ((y _).mpr le_rfl))
    ((y _).mp ((witness_iff A _).mpr le_rfl)),
    l.read_mass a.disk a.pm e,l.read_bins a.disk a.pm e⟩

theorem fee_level {A B : Finset Pt} (e : ∀ j, frequency A j=frequency B j) :
    forcing A=forcing B :=
  le_antisymm (forcing_le_bin (by rw [e]; exact forcing_bin B))
    (forcing_le_bin (by rw [← e];exact forcing_bin A))

theorem Record.enlarge (l : Record P 0 S lab v) (a : OpenEnd P h k) (t : ℕ) :
    ∃ A, Output A (h+t) k (grand S v (1:ℕ)) (grand S v X) := by
  obtain ⟨A,g⟩ := l.render a.toAttained
  by_cases b : t=0
  · subst t
    exact ⟨A,g⟩
  have u := Nat.pos_of_ne_zero b
  have z : Seam P (band t) 0 := ⟨a.at0,line_start t u,a.pairs,band_zero⟩
  have dp := Disk.join a.disk (line_disk u) 0 z.sp z.sq
  have ph := z.perfect a.pm (band_pm u)
  have j := l.expand a.pm z u
  obtain ⟨D,e,c,y,p⟩ := physical dp ph
  have w := j.read_bins dp ph e
  have q := fee_level (A:=D) (B:=A) (fun i => (w i).trans (g.bins i).symm)
  exact ⟨D,c,y,p,q.trans g.level,j.read_mass dp ph e,w⟩

def lineRow (b : Bool) : EndRow := ⟨if b then .high else .free,0⟩

theorem band_record (u : 0<t) :
    Record (band t) 0 (univ : Finset Bool) (fun b _ => b) lineRow := by
  have w := black ((band_pm u).adjacent _ _ band_zero)
  have pin (b : Bool) (g : State) (l : Legal (band t) g) (e : g (B 0)=b) :
      Same (band t) g (fun _ => b) := fun x h => (constant_band u l x h).trans e
  refine ⟨⟨fun b _ => legal_const _ b,?_,?_⟩,?_,?_,?_⟩
  · exact fun g l => ⟨_,mem_univ _,pin _ _ l rfl⟩
  · exact fun _ _ _ _ e => e _ w
  · intro x _
    cases x <;> rfl
  · intro x _
    rw [show (lineRow x).total=1 by cases x <;> rfl]
    refine ⟨⟨{B 0},⟨by simpa [Active] using w,
      fun g l _ y => pin x _ l (on_one.mp y)⟩,by simp⟩,?_⟩
    intro T a
    by_contra! o
    have l := card_eq_zero.mp (show T.card=0 by omega)
    have e := a.2 _ (legal_const _ (!x)) on_empty (by simp [On,l]) _ w
    cases x <;> contradiction
  exact fun x _ => ⟨⟨∅,⟨by simp [Active],fun g l e _ => pin x g l (on_one.mp e)⟩,
    le_rfl⟩,fun _ _ => Nat.zero_le _⟩

theorem line_sum {R : Type} [CommSemiring R] (z : R) :
    grand univ lineRow z=2*z := by
  rw [grand,show (univ : Finset Bool)={false,true} by decide,sum_pair (by decide)]
  change z^1 + z^1 = _
  ring

end Hex.Honey.Charge
