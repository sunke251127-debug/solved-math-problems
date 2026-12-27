import BandMore
import EndForce

/-! Realizability of a prescribed number of enclosed cells at a
fixed total size. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

variable {j : ℕ}

def InnerRealizes (k h j : ℕ) : Prop :=
  ∃ A : Finset Pt, Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧ A.card=h ∧ (enclosed A A).card=j

theorem EndPatch.pad (y : EndPatch P (H k+j) k j 0) (n : ℕ) :
    InnerRealizes k (H k+j+n) j := by
  obtain ⟨A,s,b,m,e,x,c,_⟩ := y.precise
  by_cases z : n=0
  · exact ⟨A,b,m,e,by simpa [z] using x,c⟩
  have pos := Nat.pos_of_ne_zero z
  have g := band_pm pos
  have seam : Seam P (band n) 0 := ⟨y.last,line_start n pos,y.pair,band_zero⟩
  have a : Joint P (band n) 0 0 :=
    ⟨seam.mp,seam.mq,crossing seam.sp seam.sq⟩
  have size := a.size y.pm g y.size (line_disk pos).flat
  have req : Need (paste P (band n)) k := by
    simpa using a.need y.pm g y.need (band_one pos).low
  have pm := seam.perfect y.pm g
  obtain ⟨L,u⟩ := y.size.named y.pm
  obtain ⟨R,r⟩ := size.named pm
  have w : Witness P.C k := by
    rw [s]
    exact (witness_iff A k).mpr e.le
  have v := band_witness seam y.pm pos u r w
  obtain ⟨C,d,f,p,t,jl⟩ := size.force pm req
  rw [d] at v
  refine ⟨C,f,p,le_antisymm ((witness_iff C k).mp v) jl,t,?_⟩
  have v : areaOf C=union (areaOf A) (line n) := by
    rw [← d,← s]
    rfl
  have eq : enclosed C C=enclosed A A := by
    ext u
    rw [in_enclosed,in_enclosed]
    change FullAt (areaOf C) u ↔ FullAt (areaOf A) u
    rw [v]
    refine ⟨band_clear (by rw [← s];exact y.last) u,?_⟩
    exact fun q => ⟨Or.inl q.1,fun i => Or.inl (q.2 i)⟩
  exact (congrArg Finset.card eq).trans c

theorem EndPatch.thick (y : EndPatch P (H k+j) k j u) {e : ℕ} (g : j ≤ e) :
    InnerRealizes k (H k+e) j := by
  have z := y.origin.pad (e-j)
  rwa [show H k+j+(e-j)=H k+e by omega] at z

theorem band_none (n : ℕ) : InnerRealizes 1 (H 1+n) 0 := by
  let t := H 1+n
  have y : 0 < t := by unfold t;rw [main_result.1];omega
  obtain ⟨A,e,w,r⟩ := (line_disk y).flat
  have a := band_one y
  have p : Need (band t) 1 := a.low
  have z : Sized (band t) t := (line_disk y).flat
  obtain ⟨M,h⟩ := z.named a.pm
  have low : 1 ≤ forcing A := low_meaning a.pm h p (by
    change Witness (line t) _
    rw [w];exact (witness_iff A _).mpr le_rfl)
  have up := upper_meaning a.pm h a.high
  change Witness (line t) _ at up
  rw [w] at up
  refine ⟨A,flat_iff_holeFree.mp r,⟨(band t).M,?_⟩,
    le_antisymm ((witness_iff A 1).mp up) low,e,?_⟩
  · rw [← w];exact a.pm
  have u (v) (m : v ∈ A) : v.2=0 := by
    have s : line t v := by rw [w];exact m
    obtain ⟨i,_,_,rfl⟩ := s
    rfl
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v m
  obtain ⟨l,o⟩ := in_enclosed.mp m
  have q := u _ (o 1)
  simp [dir,u _ l] at q

end Hex.Honey
