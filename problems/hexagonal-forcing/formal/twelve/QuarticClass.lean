import QuarticBook
import QuarticMove
import NonaCount

/-! Recover intrinsic counts for any subfamily whose membership is
detected on the measured list. The same proof works for a full
catalogue and for an invariant subclass. -/
namespace Hex.Honey.Grow
open Quartic Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {S : Stock} {P Q : Finset Pt → Prop} {n f h : ℕ}
variable {X Y : List Pt} {A : Finset Pt}

structure Analysis (P : Finset Pt → Prop) (S : Stock) (n f h : ℕ) : Prop where
  length : S.length=n
  moves : ∀ {A B}, Congruent A B → P A → P B
  sound : ∀ X ∈ S, P X.toFinset ∧ X.Nodup ∧ Signs X.toFinset
  cover : ∀ A, P A → Within S A
  unique : ∀ X ∈ S, ∀ Y ∈ S, Congruent X.toFinset Y.toFinset → X=Y
  fresh : S.Nodup
  mirrorCount : (S.filter mirrorMark).length=f
  halfCount : (S.filter turnMark).length=h

theorem QBook.analysis {k : ℕ} {v : List ℤ} {a : Buck 6}
    (p : QBook S k v a n f h) (b : Buck.distinct 6 a)
    (s : ∀ {A B}, Congruent A B → P A → P B)
    (u : ∀ X ∈ S, P X.toFinset) (e : ∀ A, P A → Within S A) : Analysis P S n f h := by
  have nd := Buck.check p.route b
  rw [← p.chart.key] at nd
  refine ⟨p.total,s,fun X x => ⟨u X x,(p.valid X x).2,p.chart.test X x (p.valid X x).2⟩,
    e,?_,List.Nodup.of_map _ nd,p.chart.mirrors,p.chart.halves⟩
  intro X x Y y c
  obtain ⟨i,rfl⟩ := List.get_of_mem x
  obtain ⟨j,rfl⟩ := List.get_of_mem y
  have q := equal_label (p.valid _ x).2 (p.valid _ y).2 c
  have l : i=j := by
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  rw [l]

namespace Analysis
variable (p : Analysis P S n f h)
include p

theorem signs (a : P A) : Signs A := by
  obtain ⟨X,x,e⟩ := p.cover _ a
  exact (p.sound _ x).2.2.move e

theorem filter_count (d : List Pt → Bool) {m : ℕ} (z : (S.filter d).length=m)
    (u : ∀ X ∈ S, d X=true ↔ Q X.toFinset)
    (t : ∀ {A B}, Congruent A B → Q A → Q B) :
    CountsClasses (fun A => P A ∧ Q A) m := by
  subst m
  let T := S.filter d
  have mem (i) := List.mem_filter.mp (List.get_mem T i)
  refine ⟨fun i : Fin T.length => (T.get i).toFinset,
    separated_complete (fun e r => ⟨p.moves e r.1,t e r.2⟩) (fun i =>
      ⟨(p.sound _ (mem i).1).1,(u _ (mem i).1).mp (mem i).2⟩) ?_ ?_⟩
  · intro i j e
    have y := p.unique _ (mem i).1 _ (mem j).1 e
    exact (p.fresh.filter d).get_inj_iff.mp y
  intro A a
  obtain ⟨X,x,e⟩ := p.cover _ a.1
  have b : X ∈ T := List.mem_filter.mpr ⟨x,(u X x).mpr (t e.symm a.2)⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem b
  exact ⟨i,e⟩

theorem mirror_iff (x : X ∈ S) : mirrorMark X=true ↔ ParityMotion true X.toFinset X.toFinset := by
  obtain ⟨_,a,b⟩ := p.sound X x
  rw [mirrorMark,axis,decide_eq_true_eq,exact_moment a,b.mirror]

theorem mirror_count :
    CountsClasses (fun A => P A ∧ ParityMotion true A A) f :=
  p.filter_count mirrorMark p.mirrorCount (fun _ x => p.mirror_iff x)
    (fun e a => mirror_move e a)

theorem half_count : CountsClasses (fun A => P A ∧ HalfTurn A) h := by
  apply p.filter_count turnMark p.halfCount _ (fun e a => half_move e a)
  intro X x
  obtain ⟨_,a,b⟩ := p.sound X x
  rw [turnMark,Quartic.half,decide_eq_true_eq,exact_cubic a,b.half]

end Analysis
end Hex.Honey.Grow
