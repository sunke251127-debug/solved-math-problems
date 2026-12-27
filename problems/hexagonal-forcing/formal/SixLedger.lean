import SixRegister
import MultiFloor
import Match6

/-! A list of actual representatives, classified simultaneously by
the total number and the histogram of maximum independent sets. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {A B : Finset Pt} {S : Shelf} {r : Entry} {k n m c : ℕ}

namespace Grow

theorem Witnesses.pair_rule (v : Witnesses S k n)
    (w : ((kinds S).map (leads k)).Nodup) (x : Within (stock S) A) (y : Within (stock S) B) :
    leadPair k A=leadPair k B ↔ ∀ j, frequency A j=frequency B j := by
  obtain ⟨_,p,u,_,a,g⟩ := v.matching x
  obtain ⟨_,q,t,_,b,h⟩ := v.matching y
  refine ⟨fun e j => ?_,fun e => Prod.ext (e _) (e _)⟩
  have z := List.inj_on_of_nodup_map w u t (g.symm.trans (e.trans h))
  exact (a j).trans ((congrArg (fun l => Poly.atD l j) z).trans (b j).symm)

theorem low_list :
    Within (stock lowShelf) A ↔ Within (stock bank6) A ∧ (maxima A).card < 2080 := by
  constructor
  · rintro ⟨L,u,g⟩
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,b⟩ := List.mem_filter.mp y
    have z := (bank6_ok.each _ a).2.2.count
    exact ⟨⟨_,List.mem_map_of_mem a,g⟩,by
      rw [g.max_count,z];exact of_decide_eq_true b⟩
  rintro ⟨⟨L,u,g⟩,d⟩
  obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
  rw [g.max_count,(bank6_ok.each _ y).2.2.count] at d
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨y,decide_eq_true d⟩),g⟩

theorem solo_not_2080 (x : Within (stock bank6) A) : (maxima A).card ≠ 2080 := by
  obtain ⟨i,g,_⟩ := bank6_ok.identifies.mp x
  have u := List.get_mem bank6 i
  rw [g.max_count,(bank6_ok.each _ u).2.2.count]
  exact of_decide_eq_true (List.all_eq_true.mp solo_misses _ u)

theorem slim_mass_bins (v : Witnesses bankSlim 6 125) (x : Within (stock bankSlim) A) :
    Optimal A 6 ∧ (maxima A).card=2080 ∧ ∀ j, frequency A j=Poly.atD slimPoly j := by
  obtain ⟨z,p,u,g,h,_⟩ := v.matching x
  obtain ⟨r,l,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp u)
  have e : r.poly=slimPoly := of_decide_eq_true (List.all_eq_true.mp slim_values _ l)
  rw [e] at g h
  exact ⟨z,g,h⟩

theorem ledger_entry (v : Witnesses bankSlim 6 125) (x : (m,c) ∈ register6) :
    Witnesses (slice earlySix m) 6 c :=
  (early_valid v).sub List.filter_sublist
    (of_decide_eq_true (List.all_eq_true.mp register_exact.2.1 (m,c) x))

theorem early_present (v : Witnesses bankSlim 6 125) (x : Within (stock earlySix) A) :
    (maxima A).card ∈ register6.map Prod.fst := by
  obtain ⟨i,g,_⟩ := (early_valid v).identifies.mp x
  have u := List.get_mem earlySix i
  rw [g.max_count,((early_valid v).each _ u).2.2.count]
  exact of_decide_eq_true (List.all_eq_true.mp register_exact.2.2.1 _ u)

theorem early_or :
    Within (stock earlySix) A ↔ Within (stock lowShelf) A ∨ Within (stock bankSlim) A := by
  simp only [earlySix,stock,List.map_append]
  constructor
  · rintro ⟨L,w,e⟩
    exact (List.mem_append.mp w).imp (fun m => ⟨L,m,e⟩) (fun m => ⟨L,m,e⟩)
  exact fun y => y.elim (fun h => h.adjoinRight _) (fun h => h.adjoinLeft _)

end Grow

namespace World
variable (D : World)

theorem six_solo_rule_of (s : SingleSix) (a : Optimal D.A 6) :
    Fintype.card D.Area=1 ↔ Within (stock bank6) D.A :=
  D.six_kind_iff_of s a .solo

theorem slim_iff_of (s : SingleSix) (a : Optimal D.A 6) :
    (maxima D.A).card=2080 ↔ D.SlimHub := by
  by_cases n : Fintype.card D.Area=1
  · exact iff_of_false (solo_not_2080 (s D a n)) (fun b => by have := b.1;omega)
  exact (D.multi_floor a n).2

end World

theorem Grow.below_iff_of (s : SingleSix) :
    Optimal A 6 ∧ (maxima A).card<2080 ↔ Within (stock lowShelf) A := by
  rw [low_list]
  refine ⟨fun ⟨a,h⟩ => ⟨?_,h⟩,fun ⟨w,h⟩ => ⟨(bank6_ok.matching w).1,h⟩⟩
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  exact s D a (by by_contra n;exact h.not_ge (D.multi_floor a n).1)

end Hex.Honey
