import SharpMean
import GapExact

/-! Quantitative second-moment separation on actual cell graphs. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

noncomputable def moment₁ (A : Finset Pt) : ℤ := costSum A id
noncomputable def moment₂ (A : Finset Pt) : ℤ := costSum A (fun j => j*(j-1))

theorem second_of_reading (a : JointOptimal A k) (e : frequency A=readout k W) :
    moment₂ A=curve (output k W) := by
  obtain ⟨M,p⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  exact (curve_graph D.A).symm.trans (congrArg curve (output_of_graph D e))

theorem scores (a : JointOptimal A k) (b : JointOptimal B k) (x : W ∈ words (n+1) r)
    (y : L ∈ words (n+1) r) (u : frequency A=readout k W) (v : frequency B=readout k L)
    (p : r≤3) (z : k-3=4*n+r) :
    moment₁ A-moment₁ B=2^(k-3)*(lowScore n (code L)-lowScore n (code W)) ∧
    (moment₁ A=moment₁ B → moment₂ A-moment₂ B=
      2^(k-3)*(halfScore n (code W)-halfScore n (code L))) := by
  obtain ⟨i,j⟩ := words_iff.mp x
  obtain ⟨o,w⟩ := words_iff.mp y
  rw [moment₁,moment₁,moment_of_reading a u,moment_of_reading b v,
    second_of_reading a u,second_of_reading b v]
  exact ⟨first_gap i o (by omega) (by omega) (by omega),
    second_gap i o (by omega) (by omega) (by omega)⟩

def spread (k : ℕ) : Set ℤ := {d | ∃ A B, JointOptimal A k ∧ JointOptimal B k ∧
  moment₁ A=moment₁ B ∧ frequency A≠frequency B ∧ d=|moment₂ A-moment₂ B|}

theorem spread_positive {d : ℤ} (g : Family k n r) (z : k-3=4*n+r) (t : d ∈ spread k) :
    2^(k-3)*leastGap n r≤d := by
  obtain ⟨A,B,a,b,e,f,rfl⟩ := t
  obtain ⟨W,x,u⟩ := g.member a
  obtain ⟨L,y,v⟩ := g.member b
  obtain ⟨i,j⟩ := words_iff.mp x
  obtain ⟨o,w⟩ := words_iff.mp y
  have t : value k W=value k L := (moment_of_reading a u).symm.trans
    (e.trans (moment_of_reading b v))
  have q := (mean_iff k i o (j.le.trans g.small) (j.trans w.symm)).mp t
  have h := (scores a b x y u v g.small z).2 e
  have p : halfScore n (code W)≠halfScore n (code L) := by
    intro m
    rw [m,sub_self,mul_zero,sub_eq_zero] at h
    exact f ((g.moments a b).mp ⟨Int.natCast_inj.mp e,Int.natCast_inj.mp h⟩)
  rw [h,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^(k-3)),← j]
  exact mul_le_mul_of_nonneg_left
    (tied_gap i o (j.le.trans g.small) (w.le.trans g.small) ((twins_iff i).mp q) p)
    (by positivity)

theorem spread_attained (g : Family k n r) (z : k-3=4*n+r) (h : 3≤n) (p : 2≤r) :
    2^(k-3)*leastGap n r ∈ spread k := by
  have y (i : ℕ) (t : i≤n) : witness n r i ∈ words (n+1) r :=
    words_iff.mpr ⟨witness_len ..,witness_sum t p⟩
  have f := y 0 (Nat.zero_le _)
  have l := y n le_rfl
  obtain ⟨A,a,u⟩ := g.realize _ l
  obtain ⟨B,b,v⟩ := g.realize _ f
  have t := (witness_sum (Nat.zero_le n) p).le.trans g.small
  have o := (witness_sum (le_refl n) p).le.trans g.small
  have e : moment₁ A=moment₁ B := by
    rw [moment₁,moment₁,moment_of_reading a u,moment_of_reading b v]
    exact ((slope_fold k (witness_len n r 0) (witness_len n r n) t
      ((witness_sum (Nat.zero_le n) p).trans (witness_sum (le_refl n) p).symm)).mpr
      ((parallel_fold n t o).mp (witness_parallel h r))).symm
  have c := (scores a b l f u v g.small z).2 e
  rw [exact_charge h p g.small] at c
  have d : (0:ℤ)<2^(k-3)*leastGap n r := mul_pos (by positivity) (leastGap_pos _ _)
  refine ⟨A,B,a,b,e,?_,by rw [c,abs_of_pos d]⟩
  intro w
  have h : moment₂ A=moment₂ B := congrArg Nat.cast ((g.moments a b).mpr w).2
  rw [h,sub_self] at c
  exact d.ne c

theorem sharp_spread (g : Family k n r) (z : k-3=4*n+r) (h : 3≤n) (p : 2≤r) :
    IsLeast (spread k) (2^(k-3)*leastGap n r) :=
  ⟨spread_attained g z h p,fun _ => spread_positive g z⟩

end Hex.Honey.Radial