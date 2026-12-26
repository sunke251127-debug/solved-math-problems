import OuterPrice

namespace Hex.Honey
open Finset
open scoped Classical
namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {i : Y} {p : Pt}

set_option maxHeartbeats 7000000 in
theorem short_side (m : Mask) (c : Bool) (r : runs m c) (k : 0 < six m)
    (d : ∃ j, skip m j=true) : six m=2 := by
  revert c k d
  refine cases6 (P:=fun s => ∀ c, runs s c → 0 < six s → (∃ j, skip s j=true) → six s=2)
    ?_ m
  decide +kernel

theorem sides_exact (h : Q.qnum+4*Q.data.D ≤ 12) (b : 2 ≤ Q.qnum)
    (m : p ∈ Q.A) (t : i ∈ Q.tags p) : degreeA (Q.T.set i) p=2 := by
  have u := Q.tag.mp t
  rw [degree_six] at u ⊢
  refine short_side _ _ ((Q.regular i).pattern p m) u ?_
  by_cases s : Q.A ⊆ {p}
  · obtain ⟨j,w,ne⟩ := not_subset.mp (show ¬ Q.near ⊆ {i} by
      intro r
      have : Q.qnum ≤ 1 := (card_le_card r).trans (le_of_eq (card_singleton i))
      omega)
    obtain ⟨q,mq,n⟩ := Q.chosen w
    rw [mem_singleton.mp (s mq)] at n
    obtain ⟨q,aq,d,rfl⟩ := degree_pos.mp (Q.tag.mp n)
    have dis : Disjoint (Q.T.set j) (Q.T.set i) := apart_cells
      (Q.T.sep (fun z => ne (mem_singleton.mpr z)))
    refine ⟨d,adj_free dis d aq (fun r => ?_)⟩
    obtain ⟨_,z,r,a⟩ := in_contact.mp r
    exact ne (mem_singleton.mpr (Q.T.unique_adj aq r a))
  obtain ⟨q,u,v⟩ := not_subset.mp s
  obtain ⟨z,r,d,rfl⟩ := Q.flat.linked.contact m u (fun e => v (mem_singleton.mpr e.symm))
  exact ⟨d,Q.isolated h m t d r⟩

end Sector
variable {A : Finset Pt} {p q : Pt}
theorem nbr_size (p : Pt) : (nbr p).card=6 := by
  rw [nbr,card_image_of_injective _ (fun _ _ h => dir_inj (add_left_cancel h)),card_univ]
  rfl

theorem degree_nbr (A : Finset Pt) (p : Pt) : degreeA A p=(nbr p ∩ A).card := by
  have e : nbr p ∩ A = (links A p).image fun i => p+dir i := by
    ext q
    simp only [mem_inter,mem_nbr,Adj,mem_image,in_links]
    exact ⟨fun ⟨⟨i,h⟩,x⟩ => ⟨i,h.symm ▸ x,h⟩,fun ⟨i,m,h⟩ => ⟨⟨i,h⟩,h ▸ m⟩⟩
  rw [e,card_image_of_injective _ (fun _ _ h => dir_inj (add_left_cancel h))]
  rfl

def wheel (p : Pt) := insert p (nbr p)
theorem wheel_size (p : Pt) : (wheel p).card=7 := by
  have n : p ∉ nbr p := fun m => (mem_nbr.mp m).ne rfl
  rw [wheel,card_insert_of_notMem n,nbr_size]

theorem wheel_sub (m : p ∈ A) (w : Wrapped A p) : wheel p ⊆ A :=
  insert_subset m (fun _ u => w.side (mem_nbr.mp u))

theorem wheel_degree (a : Adj p q) : 3 ≤ degreeA (wheel p) q := by
  obtain ⟨i,rfl⟩ := a
  let L : Finset Pt := {p,p+dir (i-1),p+dir (i+1)}
  have b (j) : p+dir j ∈ wheel p := mem_insert_of_mem (mem_nbr.mpr ⟨j,rfl⟩)
  have c : L ⊆ nbr (p+dir i) ∩ wheel p := by
    simp only [L,insert_subset_iff,singleton_subset_iff,mem_inter,mem_nbr]
    exact ⟨⟨(show Adj p (p+dir i) from ⟨i,rfl⟩).symm,mem_insert_self ..⟩,
      ⟨(adjacent_dir ..).mpr (.inr ((show ∀ j : I, j-1+1=j by decide +kernel) _)),b _⟩,
      ⟨next_adj ..,b _⟩⟩
  have ne (j : I) : p ≠ p+dir j := Adj.ne ⟨j,rfl⟩
  have d : p+dir (i-1) ≠ p+dir (i+1) := fun z =>
    (show ∀ j : I, j-1 ≠ j+1 by decide +kernel) i (dir_inj (add_left_cancel z))
  have x : L.card=3 := by simp [L,ne,d]
  rw [degree_nbr,← x]
  exact card_le_card c

/-- Equality in the triangle count, together with minimum degree two,
leaves no room for an extension of the central seven cells. -/
theorem wheel_only (m : p ∈ A) (w : Wrapped A p) (l : Meets A)
    (d : ∀ q ∈ A, 2 ≤ degreeA A q)
    (b : spanE A=A.card+5) : A=wheel p := by
  have sub := wheel_sub m w
  have c : 24 ≤ ∑ v ∈ wheel p, degreeA (wheel p) v := by
    have n : p ∉ nbr p := fun t => (mem_nbr.mp t).ne rfl
    have t : degreeA (wheel p) p=6 := by
      rw [degree_nbr,wheel,inter_eq_left.mpr (subset_insert ..),nbr_size]
    have u := sum_le_sum (s:=nbr p) (fun q h => wheel_degree (mem_nbr.mp h))
    rw [wheel,sum_insert n]
    change 24 ≤ degreeA (wheel p) p+∑ x ∈ nbr p, degreeA (wheel p) x
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,nbr_size] at u
    omega
  have a : 2*(A.card-7) ≤ ∑ q ∈ A \ wheel p, degreeA A q := by
    have k := sum_le_sum (s:=A \ wheel p) (fun q h => d q (mem_sdiff.mp h).1)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset sub,wheel_size,mul_comm] at k
    exact k
  have f := sum_sdiff sub (f:=degreeA A)
  rw [degree_internal,b] at f
  have r : ∀ q ∈ wheel p, degreeA (wheel p) q ≤ degreeA A q :=
    fun _ _ => by rw [degree_nbr,degree_nbr];exact card_le_card (inter_subset_inter (Subset.refl _) sub)
  have y (q) (e : q ∈ wheel p) : nbr q ∩ A ⊆ wheel p := by
    by_contra k
    obtain ⟨v,h,j⟩ := not_subset.mp k
    have hq : degreeA (wheel p) q < degreeA A q := by
      rw [degree_nbr,degree_nbr]
      exact card_lt_card ⟨inter_subset_inter (Subset.refl _) sub,
        fun o => j (mem_inter.mp (o h)).2⟩
    have u := sum_lt_sum r ⟨q,e,hq⟩
    omega
  exact Subset.antisymm (fun q h => l (· ∈ wheel p)
    (fun _ _ _ g t z => y _ z (mem_inter.mpr ⟨mem_nbr.mpr t,g⟩)) _
    m (mem_insert_self ..) _ h) sub

end Hex.Honey
