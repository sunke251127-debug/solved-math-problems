import LightFlow

/-! All regions except one have gap zero or one. In the absence of
geometric defects, local estimates suffice at that one remaining region. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem fee_cast (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (D.fee i:ℤ)=D.gap i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  exact Int.toNat_of_nonneg (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).1

theorem sum_fee (hk : 3≤k) (a : Optimal D.A k) :
    ∑ i, D.fee i=(k-3)%4 := by
  have t := (D.optimal_weights hk a.2.2.1 a.2.2.2).1
  simp_rw [← D.fee_cast hk a] at t
  rw [← Nat.cast_sum] at t
  exact Int.ofNat_inj.mp t

theorem fee_rest (hk : 3≤k) (a : Optimal D.A k) (r : D.Area) :
    D.fee r+(∑ i ∈ univ.erase r, D.fee i)=(k-3)%4 := by
  rw [add_sum_erase _ _ (mem_univ r),D.sum_fee hk a]

theorem large_fee (hk : 3≤k) (a : Optimal D.A k) (g : 2≤D.gap r) (n : i ≠ r) :
    D.gap i ≤ 1 := by
  have s := D.fee_rest hk a r
  have x := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨n,mem_univ i⟩)
  have := D.fee_cast hk a r
  have := D.fee_cast hk a i
  omega

theorem binary_if_flat (hk : 3≤k) (a : Optimal D.A k)
    (h : ∀ i, (D.figures i).D=0) : D.Binary := by
  intro t
  rw [D.area_card]
  by_contra b
  have e := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.2.2.1 (by omega)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (D.adjacentAreas t ∩ D.positiveRegions).card by omega)
  have := (mem_filter.mp (mem_inter.mp m).2).2
  rw [h] at this
  omega

theorem area_count_flat (hk : 3≤k) (a : Optimal D.A k) (h : ∀ i, (D.figures i).D=0) :
    Fintype.card D.Area=2*((k-3)/4)+1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  rw [D.count_areas hk l (D.clean_min a.2.2.1 a.2.2.2).2.1,sum_eq_zero (fun i _ => h i),
    add_zero]

theorem binary_nonneg (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary)
    (p : t ∈ D.joint i) : 0≤D.valence i t := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have u := (D.debit_range hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
    (D.at_area.mpr (D.at_joint.mp p).1)).2
  have y := b t
  rw [D.area_card] at y
  unfold debit at u
  omega

theorem charge_root (hk : 3≤k) (a : Optimal D.A k)
    (f : ∀ i, (D.figures i).D=0) (g : ∀ i, i ≠ r → D.gap i≤1) :
    ∃ d, D.AlignedEnds {r} d ∧ D.treeLength {r} d=2*((k-3)/4)+1 ∧
      Attains (maxima D.A).card (2^(∑ i ∈ univ.erase r, D.fee i)*D.value {r} d)
        (∀ i, i ≠ r → D.BestLight i) := by
  letI : Nonempty D.Area := ⟨r⟩
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have s := D.separated (show 2 ≤ k by omega) l
  have b := D.binary_if_flat hk a f
  obtain ⟨_,p,q⟩ := D.side_totals hk l z
  have C : D.Trunk r := ⟨s,b,D.valence_total s p q,fun i h =>
    D.can_pass hk a (g i h) (fun _ => D.binary_nonneg hk a b)⟩
  let d := fun _ : D.Gate => Mark.mk false 0
  have y : D.AlignedEnds univ d := by rw [AlignedEnds,D.no_ends];simp
  obtain ⟨d',m,h,v⟩ := D.trunk_reduce C (D.balanced_start (by omega) l z) (mem_univ r) y
  have w : D.value univ d=(maxima D.A).card := by
    rw [D.global_mass,value,D.no_ends]
    simp [weights]
  have H : D.treeLength univ d=2*((k-3)/4)+1 := by
    rw [treeLength,D.no_ends,sum_empty,card_univ,add_zero,D.area_count_flat hk a f]
  rw [H] at h
  rw [w] at v
  exact ⟨d',m,h,by simpa only [mem_univ,forall_const] using v⟩

end Hex.Honey.World
