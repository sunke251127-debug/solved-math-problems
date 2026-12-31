import NinthLeaves
import TwelveRules

/-! Twelve-terminal leaves have an optimal order-six clip and are covered by precisely the same single-area screen as the 128 drawings in the original bank. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow Frontier Charge
namespace World
variable (D : World) {i : D.Area}

theorem dozen_clip (lev : Level 13 pool13) (rows : OnStock (Screen (stock bank6) 6) pool13)
    (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures i).q=12)
    (d : (D.figures i).D=0) (w : D.gap i=3) :
    D.target i=6 ∧ Within (stock bank6) (D.clip i) := by
  unfold gap at w
  have v : D.target i=6 := by omega
  refine ⟨v,?_⟩
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  have z := D.clean_min a.2.2.1 a.2.2.2
  obtain ⟨_,r,s⟩ := D.side_totals hk l z.2.1
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at y
  have g := D.optimal_compact hk a i
  have o : Optimal (D.clip i) 6 := by
    apply D.clipped_optimal hk a (by decide) (by omega)
    rw [(D.clip_card g).2,formula,show sizeFormula 6=49 by decide]
    omega
  have b : (D.sector i).core.card=13 := by
    have e : (D.sector i).core.card=(D.figures i).z := (D.sector i).bare_card g
    omega
  obtain ⟨B,u,c,F,j⟩ := Grow.sector _ lev g d b
  obtain ⟨L,x,m,f,p,t,o'⟩ := rows B u
  have take {U} (place : (D.sector i).Assembly F U) (test : SplitAccept (stock bank6) 6 B U) :
      Within (stock bank6) (D.clip i) := by
    have e : Congruent (Seat.model B U).toFinset (D.clip i) :=
      ⟨_,F,(D.sector i).cells_of_model F g j place⟩
    have part : (Seat.part U).card=6 := by
      rw [← D.port_model F h place]
      have cap := D.target_bound (i:=i) h l r s (by omega)
      have := (cap c).1
      have := (cap (!c)).1
      have := D.ports_count h i c
      omega
    obtain ⟨X,y,w⟩ := test part (e.symm.convey o)
    exact ⟨_,y,w.trans e⟩
  exact ((D.sector i).arranged F g d j q f).2.elim (fun u => take u p)
    (fun b => b.elim (fun u => take u t) (fun u => take u o'))

end World

variable {m : ℕ} {R : Matrix m} {S : Stock} {L : List Tag}
  {C : List Pt} {P : List (Fin m × Bool)} {D : List Seat} {f : V → Fin m}
def Grow.AtDozen (S : Stock) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃k : ℕ⦄ ⦃i : D.Area⦄ ⦃t : D.Gate⦄,
    3≤k → Optimal D.A k → D.target i=6 → t ∈ D.joint i →
    Congruent A.toFinset (D.clip i) → D.BranchList i t S

theorem Grow.dozen_marked (code : Identified C R f) (v : Pruned R 6 L P)
    (b : SeatsAt C f P D) (q : ∀ s ∈ D, Posed S C.toFinset s.1 (Seat.cap s).toFinset) :
    AtDozen S C := by
  intro D k i t hk a y p g
  obtain ⟨c,F,e⟩ := g
  obtain ⟨C,rfl⟩ := code
  have o := D.optimal_compact hk a i
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  have m := v.keep (K.eligible hk a p (by omega))
  exact D.marked_branch o e.symm q (D.display_from_blocks o e.symm b l m p)

theorem World.dozen_leaf (D : World) {i : D.Area} {t : D.Gate}
    (lev : Level 13 pool13) (rows : OnStock (Screen (stock bank6) 6) pool13)
    (hk : 3≤k) (a : Optimal D.A k) (p : t ∈ D.joint i)
    (q : (D.figures i).q=12) (d : (D.figures i).D=0) (w : D.gap i=3)
    (r : OnStock (AtDozen S) (stock bank6)) : D.BranchList i t S := by
  obtain ⟨z,A,b,e⟩ := D.dozen_clip lev rows hk a q d w
  exact r A b D hk a z p e

end Hex.Honey
