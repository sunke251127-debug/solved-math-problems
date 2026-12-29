import QuarticClass

/-! On a certified list with pairwise distinct residues, one sign
bit also distinguishes the orientation-preserving classes. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {A B : Finset Pt}

namespace Quartic

def residue (A : Finset Pt) : ℕ :=
  (light (moment A)).toNat % 2147483618

def signedLabel (A : Finset Pt) : ℕ :=
  2*residue A + if 0<hand (moment A) then 1 else 0

theorem residue_bound (A : Finset Pt) : residue A < 2^31 :=
  (Nat.mod_lt _ (by decide : 0<2147483618)).trans (by decide)

theorem signed_bound (A : Finset Pt) : signedLabel A < 2^32 := by
  have := residue_bound A
  unfold signedLabel
  split <;> omega

theorem label_as_residue {X : List Pt} (a : X.Nodup) :
    label (read X)=(residue X.toFinset:ℤ) := by
  rw [label,exact_moment a,residue]

theorem direct_label (t : Direct A B) : signedLabel A=signedLabel B := by
  obtain ⟨g,m,rfl⟩ := t
  rw [signedLabel,signedLabel,residue,residue,pose,(oriented g _).1,(oriented g _).2,m]
  rfl

theorem direct_test (s : Signs A) (e : Congruent A B) (h : signedLabel A=signedLabel B) :
    Direct A B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  cases u : g.mirror with
  | false => exact ⟨g,u,rfl⟩
  | true =>
    have z : hand (moment A)=0 := by
      rw [signedLabel,signedLabel,residue,residue,pose,(oriented g _).1,(oriented g _).2,
        u,if_pos rfl] at h
      split_ifs at h <;> omega
    have b : ParityMotion true A (A.image g.map) := ⟨g,u,rfl⟩
    exact (s.mirror.mp z).trans b

end Quartic

namespace Grow.QBook
open Quartic
variable {S : Stock} {v : List ℤ} {a : Buck 6} {k n f h : ℕ}
variable (p : QBook S k v a n f h) (b : Buck.distinct 6 a)

include p b in
theorem residue_iff (r : Within S A) (t : Within S B) :
    Congruent A B ↔ residue A=residue B := by
  refine ⟨fun c => by rw [residue,residue,c.fourth],?_⟩
  obtain ⟨X,x,g⟩ := r
  obtain ⟨Y,y,d⟩ := t
  intro z
  have e : label (read X)=label (read Y) := by
    rw [label_as_residue (p.valid _ x).2,label_as_residue (p.valid _ y).2]
    rw [residue,residue,g.fourth,d.fourth]
    exact congrArg (fun n : ℕ => (n:ℤ)) z
  have nd := Buck.check p.route b
  rw [← p.chart.key] at nd
  obtain ⟨i,rfl⟩ := List.get_of_mem x
  obtain ⟨j,rfl⟩ := List.get_of_mem y
  have l : i=j := by
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using e
  subst j
  exact g.symm.trans d

include p b in
theorem signed_iff (r : Within S A) (t : Within S B) :
    Direct A B ↔ signedLabel A=signedLabel B := by
  refine ⟨direct_label,fun e => ?_⟩
  have z : residue A=residue B := by
    unfold signedLabel at e
    split_ifs at e <;> omega
  have c := (p.residue_iff b r t).mpr z
  obtain ⟨X,x,g⟩ := r
  exact direct_test ((p.chart.test X x (p.valid X x).2).move g) c e

theorem empty_book (k : ℕ) : QBook [] k [] (Buck.split 25 6 []) 0 0 0 :=
  ⟨fun _ m => (List.not_mem_nil m).elim,
    ⟨fun _ m => (List.not_mem_nil m).elim,rfl,rfl,rfl⟩,rfl,rfl⟩

end Grow.QBook
end Hex.Honey
