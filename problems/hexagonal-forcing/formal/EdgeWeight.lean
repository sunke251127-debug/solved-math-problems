import SixCells

/-! Incidence weights.  Every incident weight lies in {-1,0,1} even for
the wider class where only the outer layer is minimum. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

noncomputable def valence (i : D.Area) (t : D.Gate) := D.weight (D.hue t.val) i t.val

theorem hue_side (s : D.Separated) (t : D.Gate) : t.val ∈ D.starts (D.hue t.val) :=
  (D.side_eq s (D.gate t)).mpr rfl

theorem hue_port (s : D.Separated) (a : i ∈ D.adjacentAreas t) :
    t.val ∈ D.ports (D.hue t.val) i :=
  D.atPort.mpr ⟨(D.near ..).mpr (D.at_area.mp a),D.hue_side s t⟩

theorem valence_total (s : D.Separated) (a : (D.starts true).card=k)
    (b : (D.starts false).card=k) (t : D.Gate) :
    (∑ i ∈ D.adjacentAreas t, D.valence i t)=1 := by
  refine (sum_subset (subset_univ _) ?_).trans (D.weight_sum s a b (D.hue_side s t))
  intro i _ n
  have g : t.val ∉ D.sites i := mt ((D.near ..).mp) (mt D.at_area.mpr n)
  simp [valence,weight,D.flux_support i (.inl g)]

theorem edge_sum (s : D.Separated) (a : (D.starts true).card=k)
    (b : (D.starts false).card=k) (i : D.Area) :
    (∑ t ∈ D.split.neighbors i, D.valence i t)=2*D.target i := by
  let V := fun x => D.weight (D.hue x) i x
  have e : (∑ t ∈ D.split.neighbors i, D.valence i t) =
      ∑ x ∈ D.ports true i ∪ D.ports (!true) i,V x := by
    rw [D.ports_pair,sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
    rfl
  have u (c : Bool) : (∑ x ∈ D.ports c i,V x)=D.target i := by
    rw [D.target_eq s a b c]
    refine sum_congr rfl fun x m => ?_
    have h := (D.atPort.mp m).2
    exact congrArg (fun y => D.weight y i x) ((D.side_eq s (D.in_gate h)).mp h)
  rw [e,sum_union ((D.sep_view s true).mono (D.port_sub true i) (D.port_sub (!true) i)),u,u,two_mul]

theorem valence_le (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (m : i ∈ D.adjacentAreas t) :
    D.valence i t ≤ 1 :=
  (D.weight_pattern hk l z).2.2.2 _ i _ (D.hue_port (D.separated (by omega) l) m)

theorem edge_weight (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (m : i ∈ D.adjacentAreas t) :
    2-(D.numRegion t:ℤ) ≤ D.valence i t ∧ -1 ≤ D.valence i t ∧
    D.valence i t ≤ 1 ∧
    (D.valence i t < 0 → D.valence i t= -1 ∧ D.numRegion t=3 ∧
      ∀ j ∈ D.adjacentAreas t, j ≠ i → D.valence j t=1) := by
  obtain ⟨_,a,b⟩ := D.side_totals hk l z
  have u := D.valence_total (D.separated (by omega) l) a b t
  rw [← add_sum_erase _ _ m] at u
  have p (j) (n : j ∈ (D.adjacentAreas t).erase i) := D.valence_le hk l z (mem_erase.mp n).2
  have r : (∑ _j ∈ (D.adjacentAreas t).erase i,(1:ℤ))+1=(D.numRegion t:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one,← D.area_card,card_erase_of_mem m]
    have := card_pos.mpr ⟨_,m⟩
    omega
  have y := sum_le_sum p
  have := (D.arity hk l z t).1
  refine ⟨by omega,by omega,D.valence_le hk l z m,fun v => ⟨by omega,by omega,?_⟩⟩
  intro j w n
  by_contra g
  have x := sum_lt_sum p ⟨j,mem_erase.mpr ⟨n,w⟩,lt_of_le_of_ne (D.valence_le hk l z w) g⟩
  omega

theorem sign_rule (hk : 3 ≤ k) (e : forcing D.A=k) (h : D.A.card=H k)
    (m : i ∈ D.adjacentAreas t) :
    D.valence i t ∈ ({-1,0,1} : Finset ℤ) ∧
    (D.valence i t < 0 → (D.room t.val).card=6 ∧
      (D.adjacentAreas t ∩ D.positiveRegions).card=1 ∧
      ∀ j ∈ D.adjacentAreas t, j ≠ i → D.valence j t=1) := by
  subst k
  obtain ⟨_,r,s,g⟩ := D.edge_weight hk (D.firm (witness_iff D.A)) (D.clean_min rfl h).2.1 m
  obtain ⟨_,p,_,a,_⟩ := D.six_cells hk rfl h t
  simp only [mem_insert,mem_singleton]
  exact ⟨by omega,fun v => ⟨by have := (g v).2.1;omega,a (g v).2.1.ge,(g v).2.2⟩⟩
end Hex.Honey.World
