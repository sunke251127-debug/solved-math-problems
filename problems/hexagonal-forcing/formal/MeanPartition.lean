import AllUnequal
import FibreCounts

/-! The disjoint union over sorted representatives gives both the
number of first moments and the weighted count of all spectra. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

theorem mean_inj (k n : ℕ) (b : r≤3) :
    Set.InjOn (value k) ↑(packs (·≤·) (n+1) r) := by
  intro W h L g z
  obtain ⟨x,y,w⟩ := mem_packs.mp h
  obtain ⟨e,f,l⟩ := mem_packs.mp g
  exact sorted_unique (x.trans e.symm) w l ((mean_iff k x e (by omega) (by omega)).mp z)

noncomputable def packet (k : ℕ) (W : List ℕ) := (cousins W).image (readout k)

theorem packet_label (u : W ∈ words (n+1) r) (h : r≤3) (p : L ∈ cousins W) :
    value k W=value k L := by
  obtain ⟨x,y⟩ := words_iff.mp u
  obtain ⟨e,s,t⟩ := mem_cousins.mp p
  exact (mean_iff k x (e.trans x) (by omega) s.symm).mpr t

theorem packet_partition (k n r : ℕ) :
    (words (n+1) r).image (readout k)=(packs (·≤·) (n+1) r).biUnion (packet k) := by
  ext f
  rw [mem_image,mem_biUnion]
  constructor
  · rintro ⟨W,u,rfl⟩
    obtain ⟨x,y⟩ := words_iff.mp u
    obtain ⟨L,e,t,a,h⟩ := sorted_rep W
    have z : twins L W := by
      intro i j g
      rcases h i j (by omega) with ⟨p,q⟩|⟨p,q⟩
      · exact Or.inl ⟨p.symm,q.symm⟩
      exact Or.inr ⟨q.symm,p.symm⟩
    exact ⟨L,mem_packs.mpr ⟨e.trans x,t.trans y,a⟩,mem_image.mpr
      ⟨W,mem_cousins.mpr ⟨e.symm,t.symm,z⟩,rfl⟩⟩
  rintro ⟨L,h,t⟩
  obtain ⟨x,y,_⟩ := mem_packs.mp h
  obtain ⟨W,p,rfl⟩ := mem_image.mp t
  obtain ⟨a,b,_⟩ := mem_cousins.mp p
  exact ⟨W,words_iff.mpr ⟨a.trans x,b.trans y⟩,rfl⟩

theorem packets_disjoint (k n : ℕ) (h : r≤3) :
    (↑(packs (·≤·) (n+1) r) : Set (List ℕ)).PairwiseDisjoint (packet k) := by
  intro W u L v z
  refine disjoint_left.mpr ?_
  intro f p q
  obtain ⟨U,a,rfl⟩ := mem_image.mp p
  obtain ⟨V,b,e⟩ := mem_image.mp q
  have x : value k V=value k U := congrArg slope ((readout_iff k V U).mp e)
  have y := packet_label (k:=k) (mem_filter.mp u).1 h a
  have t := packet_label (k:=k) (mem_filter.mp v).1 h b
  exact z (mean_inj k n h u v (y.trans (x.symm.trans t.symm)))

theorem total_packets (n : ℕ) (h : r≤3) : spectraCount n r=
    ∑ W ∈ packs (·≤·) (n+1) r, 2^(asym W-1) := by
  rw [← spectrum_count n 0 h,packet_partition,card_biUnion (packets_disjoint 0 n h)]
  refine sum_congr rfl fun W u => ?_
  obtain ⟨x,y,_⟩ := mem_packs.mp u
  exact count_cousins _ x (by omega)

end Hex.Honey.Radial