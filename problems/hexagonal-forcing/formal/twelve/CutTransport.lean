import CutLoad

/-! A local certificate for all terminal-side cell counts. Balances determine each entry modulo the total area, then its strict range determines it exactly. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure SideFlow (f : D.Area → D.Gate → ℕ) : Prop where
  range : ∀ i t, i ∈ D.adjacentAreas t → f i t<D.A.card
  gate : ∀ t, (∑ i ∈ D.adjacentAreas t, f i t)=D.A.card*(D.numRegion t-1)
  row : ∀ i, (∑ t ∈ D.split.neighbors i, f i t)+D.massAt i=D.A.card

variable {D} {f : D.Area → D.Gate → ℕ} {U : Finset D.Gate} {V : Finset D.Area}

theorem SideFlow.identify (s : D.SideFlow f) (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    f i t=∑ j ∈ V, D.massAt j := by
  have g (x : D.Gate) : (∑ j ∈ D.adjacentAreas x, (f j x:ℤ))=
      (D.A.card:ℤ)*((D.numRegion x-1:ℕ):ℤ) := by
    exact_mod_cast s.gate x
  have r (j : D.Area) : (∑ x ∈ D.split.neighbors j, (f j x:ℤ))=
      (D.A.card:ℤ)-D.massAt j := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast s.row j
  have z := D.cut_formula h c (fun j x => (f j x:ℤ))
  simp only [g,r,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at z
  have b : (f i t:ℤ)=(∑ j ∈ V, (D.massAt j:ℤ))+(D.A.card:ℤ)*
      ((∑ x ∈ U, ((D.numRegion x-1:ℕ):ℤ))-V.card) := by
    rw [z,mul_sub,mul_comm (D.A.card:ℤ) V.card]
    omega
  have m := congrArg (fun y : ℤ => y % (D.A.card:ℤ)) b
  have l : (∑ j ∈ V, (D.massAt j:ℤ)) < D.A.card := by
    exact_mod_cast D.partial_massAt hk a c.2.1
  have p : (f i t:ℤ)<D.A.card := by exact_mod_cast s.range i t h
  dsimp only at m
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) p,
    Int.emod_eq_of_lt (sum_nonneg (fun _ _ => by omega)) l] at m
  exact_mod_cast m

theorem SideFlow.card (s : D.SideFlow f) (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    (D.sectionCells U V).card=f i t+2 := by
  rw [D.section_volume hk a h c,s.identify hk a h c]

theorem SideFlow.unique {g : D.Area → D.Gate → ℕ}
    (s : D.SideFlow f) (w : D.SideFlow g) (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) : f i t=g i t := by
  obtain ⟨_,_,m⟩ := D.tree_cut h
  rw [s.identify hk a h m,w.identify hk a h m]

end Hex.Honey.World
