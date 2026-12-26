import ReflectGrid
namespace Hex.Honey.Reflect
open Finset
variable {P Q : Patch} {i j o : Pt} {k l h r : ℕ} {C : Cells}

variable (s : ℤ)
theorem rev_adj {p q} (e : Adj p q) : Adj (tr s p) (tr s q) := by
  obtain ⟨i,rfl⟩ := e
  have d : ∀ j : I, dir (1-j)=tr 0 (dir j) := by decide +kernel
  refine ⟨1-i,?_⟩
  rw [d]
  ext <;> simp only [tr,Prod.fst_add,Prod.snd_add] <;> omega

theorem rev_size (z : Sized P h) : Sized (rev s P) h := by
  obtain ⟨A,rfl,u,f⟩ := z
  let F := A.image (tr s)
  have sz : F.card=A.card := card_image_of_injective _ (tr_inj s)
  have eq : (fun x => x ∈ F)=(fun x => x ∈ A) ∘ tr (-s) := by
    funext v
    apply propext
    rw [show F=A.image (tr s) from rfl,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨a,g,rfl⟩
      rwa [tr_back]
    · exact fun m => ⟨_,m,tr_other ..⟩
  refine ⟨F,sz,by rw [eq,rev,u],f.non.image _,?_,?_⟩
  · intro U step x a j y b
    obtain ⟨p,u,rfl⟩ := mem_image.mp a
    obtain ⟨q,w,rfl⟩ := mem_image.mp b
    exact f.linked (fun v => U (tr s v))
      (fun _ m _ n e => step _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ n)
        (rev_adj s e)) p u j q w
  · have v : verts F=(verts A).image (tv s) := by
      ext w
      rw [live_repr,eq,mem_image]
      constructor
      · exact fun l => ⟨_,(live_repr _ _).mpr (awayV s l),tv_other ..⟩
      · rintro ⟨t,m,rfl⟩
        exact towardV s ((live_repr _ _).mp m)
    have e : edges F=(edges A).image (te s) := by
      ext ⟨a,b⟩
      rw [edge_repr,eq,mem_image]
      constructor
      · exact fun l => ⟨_,(edge_repr _ _).mpr (away s l),by simp [te]⟩
      · rintro ⟨⟨p,q⟩,m,both⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
        exact toward s ((edge_repr _ _).mp m)
    rw [v,e,sz,card_image_of_injective _ (tv_inj s),card_image_of_injective _ (te_inj s)]
    exact f.euler
end Hex.Honey.Reflect
