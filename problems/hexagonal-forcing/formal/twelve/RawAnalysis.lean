import QuarticReport

/-! Short catalogues may be checked directly on their lists of cells, including all stabilizer tests. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


open Quartic

variable {S : Stock} {v : List ℤ} {f h n : ℕ} {P : Finset Pt → Prop}

theorem directly_measured (g : Pose)
    (c : Quartic.inspect (S.map fun X => trace g X (Quartic.read X)) v f h=true) :
    Measured S v f h := by
  simp only [Quartic.inspect,Bool.and_eq_true,List.all_eq_true,List.mem_map,decide_eq_true_eq,
    List.map_map,List.filter_map,List.length_map,Function.comp_def] at c
  obtain ⟨⟨⟨p,q⟩,y⟩,z⟩ := c
  refine ⟨fun X x e => checked_ok (g:=g) e ?_,q,y,z⟩
  exact p (trace g X (Quartic.read X)) ⟨X,x,rfl⟩

theorem measured_analysis (z : Measured S v f h) (b : v.Nodup) (r : S.length=n)
    (s : ∀ {A B}, Congruent A B → P A → P B)
    (u : ∀ X ∈ S, P X.toFinset ∧ X.Nodup) (e : ∀ A, P A → Within S A) :
    Analysis P S n f h := by
  have nd := b
  rw [← z.key] at nd
  refine ⟨r,s,fun X x => ⟨(u X x).1,(u X x).2,z.test X x (u X x).2⟩,
    e,?_,List.Nodup.of_map _ nd,z.mirrors,z.halves⟩
  intro X x Y y c
  obtain ⟨i,rfl⟩ := List.get_of_mem x
  obtain ⟨j,rfl⟩ := List.get_of_mem y
  have q := equal_label (u _ x).2 (u _ y).2 c
  have l : i=j := by
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  rw [l]

end Hex.Honey.Grow
