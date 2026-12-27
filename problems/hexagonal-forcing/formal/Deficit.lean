import CutBalance

/-! The incidence equations used by the tree generator. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

noncomputable def debit (i : D.Area) (t : D.Gate) : ℤ := 1-D.valence i t
noncomputable def demand (i : D.Area) : ℤ :=
  2*D.gap i+6-((D.figures i).q:ℤ)-4*((D.figures i).D:ℤ)

theorem terminal_debit (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (t : D.Gate) :
    (∑ i ∈ D.adjacentAreas t, D.debit i t)=(D.numRegion t:ℤ)-1 := by
  obtain ⟨_,s,b⟩ := D.side_totals hk l z
  simp only [debit,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    D.area_card,D.valence_total (D.separated (by omega) l) s b]

theorem area_debit (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    (∑ t ∈ D.split.neighbors i, D.debit i t)=D.demand i := by
  obtain ⟨_,s,b⟩ := D.side_totals hk l z
  simp only [debit,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    D.edge_sum (D.separated (by omega) l) s b]
  have e : (D.split.neighbors i).card=(D.figures i).q := rfl
  unfold demand gap
  omega

theorem debit_range (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (m : i ∈ D.adjacentAreas t) :
    0 ≤ D.debit i t ∧ D.debit i t ≤ (D.numRegion t:ℤ)-1 := by
  obtain ⟨v,_,u,_⟩ := D.edge_weight hk l z m
  unfold debit
  omega

theorem private_value (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (m : t ∈ D.split.neighbors i) (n : t ∉ D.joint i) :
    D.valence i t=1 := by
  obtain ⟨a,b⟩ := D.debit_range hk l z (D.at_area.mpr m)
  have h : ¬ 2 ≤ D.numRegion t := fun e => n (D.at_joint.mpr ⟨m,e⟩)
  unfold debit at a b
  omega

theorem shared_debit (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    (∑ t ∈ D.joint i, D.debit i t)=D.demand i := by
  refine (sum_subset (filter_subset _ _) ?_).trans (D.area_debit hk l z i)
  intro t a n
  simp [debit,D.private_value hk l z a n]

theorem debit_unique (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (X : D.Area → D.Gate → ℤ)
    (col : ∀ t, (∑ i ∈ D.adjacentAreas t, X i t)=(D.numRegion t:ℤ)-1)
    (row : ∀ i, (∑ t ∈ D.split.neighbors i, X i t)=D.demand i)
    (a : i ∈ D.adjacentAreas t) : X i t=D.debit i t :=
  D.balance_unique X D.debit (fun x => (col x).trans (D.terminal_debit hk l z x).symm)
    (fun j => (row j).trans (D.area_debit hk l z j).symm) a

theorem debit_formula {U : Finset D.Gate} {V : Finset D.Area} (hk : 3 ≤ k)
    (l : Lower (OrderStates D.le) k) (z : D.A.card=H k+D.centres)
    (a : i ∈ D.adjacentAreas t) (cut : D.IsCut i t U V) :
    D.debit i t=(∑ x ∈ U, ((D.numRegion x:ℤ)-1))-∑ j ∈ V, D.demand j := by
  rw [D.cut_formula a cut D.debit]
  simp only [D.terminal_debit hk l z,D.area_debit hk l z]

end Hex.Honey.World
