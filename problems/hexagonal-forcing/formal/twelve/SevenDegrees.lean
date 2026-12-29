import SevenArcs

/-! The twelve contacts use every incidence. Read both directions of adjacency and the numbers of ports from these small lists. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

namespace Census16
variable {D : World} {L : List Pt} {R : Matrix m} {f : V → Fin m}

variable {z : Seven ≃ D.Area} {Y : Sheet} {G : Groups m}

structure Complete (z : Seven ≃ D.Area) (Y : Sheet) : Prop where
  degree_eq : ∀ i, (D.joint (z i)).card=degree Y i
  adjacent : ∀ i j, D.AdjArea (z i) (z j) ↔ j ∈ neighbours Y i

theorem Occurs.complete (c : Occurs z Y) (w : ContactCheck G Y f)
    (a : Optimal D.A 16) : Complete z Y := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=3) a
  have b := (D.one_root (n:=3) (by decide) a g).1.binary
  have h := c.bound w.2.1 b
  have v : (∑ i, degree Y i)=12 := (ids_sum _).symm.trans w.1
  have l : (∑ i, (D.joint (z i)).card)≤12 :=
    (Equiv.sum_comp z (fun i => (D.joint i).card)).le.trans (D.twelve_hits a)
  have u (i : Seven) : (D.joint (z i)).card=degree Y i := by
    by_contra n
    have r := sum_lt_sum (s:=univ) (fun i _ => h i)
      ⟨i,mem_univ i,lt_of_le_of_ne (h i) (Ne.symm n)⟩
    exact r.not_ge (l.trans v.ge)
  refine ⟨u,fun i j => ⟨fun e => ?_,c i j⟩⟩
  have eq : (neighbours Y i).toFinset.image z=actual D (z i) := by
    apply eq_of_subset_of_card_le
    · intro _ m
      obtain ⟨j,p,rfl⟩ := mem_image.mp m
      exact (actual_iff b _ _).mpr (c i j (List.mem_toFinset.mp p))
    rw [actual_degree,u,card_image_of_injective _ z.injective,
      List.toFinset_card_of_nodup (w.2.1 i)]
    exact le_rfl
  have m := (actual_iff b _ _).mpr e
  rw [← eq] at m
  obtain ⟨v,p,d⟩ := mem_image.mp m
  exact z.injective d ▸ List.mem_toFinset.mp p

def portsAt (G : Groups m) (i : Seven) := 2*(pts G i).length/5+2

theorem ports_at (a : Optimal D.A 16) (w : GroupsCheck G L R f)
    (e : ∀ i, (z i).val=(pts G i).toFinset) (i : Seven) :
    (D.figures (z i)).q=portsAt G i := by
  have h := D.bare_size (n:=3) (by decide) a (z i)
  rw [e,List.toFinset_card_of_nodup (w.2.1 i).2.1] at h
  unfold portsAt
  omega

end Census16

end Hex.Honey
