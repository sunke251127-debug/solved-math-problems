import ShelfSummary
import Bank6
import JointMinimum

/-! The first two mass levels of the single-region list.
The finite computations depend on the polynomials, not the embeddings. -/
namespace Hex.Honey.Grow
open Finset Frontier
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {k n m : ℕ} {T : Shelf} {A : Finset Pt}

theorem Witnesses.joint_of_iff (a : Witnesses T k n)
    (c : ∀ A, JointOptimal A k ↔ Within (stock T) A) :
    JointCatalogue (stock T) k n := by
  have valid : ∀ L ∈ stock T, JointOptimal L.toFinset k := by
    intro L m
    exact (c _).mpr ⟨_,m,Congruent.refl _⟩
  refine ⟨by rw [stock,List.length_map,a.size],valid,fun A => ⟨fun b => ?_,?_⟩⟩
  · obtain ⟨L,t,g⟩ := (c _).mp b
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
    refine ⟨i,g,fun j h => ?_⟩
    apply Fin.ext
    have y := a.sep ⟨j.val,by simpa [stock] using j.isLt⟩
      ⟨i.val,by simpa [stock] using i.isLt⟩ (by simpa [stock] using h.trans g.symm)
    exact congrArg (@Fin.val T.length) y
  rintro ⟨i,s,_⟩
  exact (c _).mpr ⟨_,List.get_mem _ i,s⟩

def lowSix : Poly := [0,0,0,0,0,0,126,254,130,2]

theorem solo_floor : bank6.all (fun r => decide (r.poly=lowSix ∨ 832≤Poly.total r.poly))=true := by
  decide +kernel

theorem first_six : Witnesses (slice bank6 512) 6 11 :=
  bank6_ok.sub List.filter_sublist (by decide +kernel)

theorem second_six : Witnesses (slice bank6 832) 6 10 :=
  bank6_ok.sub List.filter_sublist (by decide +kernel)

theorem solo_mass (x : Within (stock bank6) A) :
    ((maxima A).card=512 ∧ ∀ j, frequency A j=Poly.atD lowSix j) ∨ 832 ≤ (maxima A).card := by
  obtain ⟨_,p,u,m,h,_⟩ := bank6_ok.matching x
  obtain ⟨r,v,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp u)
  rcases of_decide_eq_true (List.all_eq_true.mp solo_floor r v) with e|e
  · rw [e] at m h
    exact .inl ⟨m,h⟩
  exact .inr (m.symm ▸ e)

theorem J6_upper : J 6≤512 := by
  have x : item6_0 ∈ bank6 := by exact List.mem_cons_self
  have v := bank6_ok.each _ x
  exact (J_le (by decide) v.1).trans v.2.2.count.le

end Hex.Honey.Grow
