import Angular
import Mathlib.Data.List.Chain

/-! Reduce congruence separation on certified lists to distinct
integer keys. Each geometric check and each key may be verified
in a separate compilation unit. -/
namespace Hex.Honey.Grow
open Finset Angular
variable {B : List Pt} {L M : Stock} {a b : List ℤ} {k n : ℕ}

def localKey (B : List Pt) :=
  let t : ℤ := B.length
  let c := B.sum
  norm (B.map fun p => ripple (t*p.1-c.1,t*p.2-c.2)).sum

theorem local_exact (h : B.Nodup) : localKey B=key B.toFinset := by
  have g : ∑ q ∈ B.toFinset, q=B.sum := by
    rw [List.sum_toFinset _ h]
    simp
  have s (p : Pt) : baryVector B.toFinset p =
      ((B.length:ℤ)*p.1-B.sum.1,(B.length:ℤ)*p.2-B.sum.2) := by
    rw [baryVector,List.toFinset_card_of_nodup h,g]
    ext <;> simp
  unfold key
  rw [List.sum_toFinset _ h]
  simp only [localKey,s]

structure IdentifiesList (L : Stock) (a : List ℤ) (k : ℕ) : Prop where
  valid : ∀ B ∈ L, Optimal B.toFinset k ∧ B.Nodup
  key : L.map localKey=a

theorem IdentifiesList.add (h : IdentifiesList L a k) (u : IdentifiesList M b k) :
    IdentifiesList (L ++ M) (a ++ b) k := by
  refine ⟨fun B m => (List.mem_append.mp m).elim (h.valid B) (u.valid B),?_⟩
  rw [List.map_append,h.key,u.key]

theorem IdentifiesList.complete (h : IdentifiesList L a k) (d : a.Nodup) (e : a.length=n)
    (c : ∀ A, Optimal A k → Within L A) : Catalogue L k n := by
  have nd : (L.map localKey).Nodup := h.key.symm ▸ d
  refine ⟨by rw [← h.key,List.length_map] at e;exact e,fun _ v => (h.valid _ v).1,
    fun A => ⟨fun t => ?_,?_⟩⟩
  · obtain ⟨B,m,y⟩ := c A t
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    refine ⟨i,y,fun j u => ?_⟩
    have q : localKey (L.get j)=localKey (L.get i) := by
      rw [local_exact (h.valid _ (List.get_mem _ j)).2,local_exact (h.valid _ m).2]
      exact (u.trans y.symm).angular
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=j.val) (j:=i.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  rintro ⟨i,u,_⟩
  exact u.convey (h.valid _ (List.get_mem L i)).1

end Hex.Honey.Grow
