import LocalPalette
import AngularList

/-! The nineteen listed tiles are pairwise noncongruent. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem tile_keys : (tileBank.map localKey).Nodup := by decide +kernel

theorem tile_clean : ∀ B ∈ tileBank, B.Nodup := by
  have d : tileBank.all (fun B => decide B.Nodup)=true := by decide +kernel
  exact fun B m => of_decide_eq_true (List.all_eq_true.mp d B m)

theorem tile_rigid {i j : Fin tileBank.length}
    (g : Congruent (tileBank.get i).toFinset (tileBank.get j).toFinset) : i=j := by
  have q : localKey (tileBank.get i)=localKey (tileBank.get j) := by
    rw [local_exact (tile_clean _ (List.get_mem _ i)),local_exact (tile_clean _ (List.get_mem _ j))]
    exact g.angular
  apply Fin.ext
  apply (tile_keys.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
  simpa using q

theorem tile_unique {A : Finset Pt} :
    Within tileBank A ↔ ∃! i : Fin tileBank.length, Congruent (tileBank.get i).toFinset A := by
  constructor
  · rintro ⟨B,m,g⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    exact ⟨i,g,fun _ u => tile_rigid (u.trans g.symm)⟩
  rintro ⟨i,g,_⟩
  exact ⟨_,List.get_mem _ i,g⟩

end Hex.Honey.Grow
