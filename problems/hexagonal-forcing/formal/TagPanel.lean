import Phase
import LongBoard

/-! Short integer labels computed with both moments. An equality
of labels is never used to infer congruence. -/
namespace Hex.Honey
open Finset Angular
variable {A D : Finset Pt}

theorem Congruent.short (h : Congruent A D) :
    (Angular.combined A).toNat % 2147483647=(Angular.combined D).toNat % 2147483647 := by rw [h.combined]

namespace Grow
variable {B : List Pt} {L M : Stock} {a b : List ℤ} {k n : ℕ}

def shortKey (B : List Pt) : ℤ := ((bothKeys B).toNat % 2147483647 : ℕ)

theorem short_exact (h : B.Nodup) :
    shortKey B=((Angular.combined B.toFinset).toNat % 2147483647 : ℕ) := by
  rw [shortKey,combined_exact h]

structure Tagged (L : Stock) (a : List ℤ) (k : ℕ) : Prop where
  valid : ∀ B ∈ L, Optimal B.toFinset k ∧ B.Nodup
  key : L.map shortKey=a

theorem Tagged.add (h : Tagged L a k) (u : Tagged M b k) :
    Tagged (L ++ M) (a ++ b) k := by
  refine ⟨fun B m => (List.mem_append.mp m).elim (h.valid B) (u.valid B),?_⟩
  rw [List.map_append,h.key,u.key]

theorem Tagged.complete (h : Tagged L a k) (d : a.Nodup) (e : a.length=n)
    (c : ∀ A, Optimal A k → Within L A) : Catalogue L k n := by
  have nd : (L.map shortKey).Nodup := h.key.symm ▸ d
  refine ⟨by rw [← h.key,List.length_map] at e;exact e,fun _ v => (h.valid _ v).1,
    fun A => ⟨fun t => ?_,?_⟩⟩
  · obtain ⟨B,m,y⟩ := c A t
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    refine ⟨i,y,fun j u => ?_⟩
    have q : shortKey (L.get j)=shortKey (L.get i) := by
      rw [short_exact (h.valid _ (List.get_mem _ j)).2,short_exact (h.valid _ m).2]
      exact congrArg Nat.cast (u.trans y.symm).short
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=j.val) (j:=i.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  rintro ⟨i,u,_⟩
  exact u.convey (h.valid _ (List.get_mem L i)).1


variable {i j : ℕ} {v w : List ℤ}

def TagChunks (L : Stock) (i : ℕ) (v : List ℤ) :=
  L.map shortKey=v ++ (L.drop i).map shortKey

theorem TagChunks.first (e : ((L.drop 0).take i).map shortKey=v) : TagChunks L i v := by
  unfold TagChunks
  rw [← e,List.drop_zero,← List.map_append,List.take_append_drop]

theorem TagChunks.next (a : TagChunks L i v) (e : ((L.drop i).take j).map shortKey=w) :
    TagChunks L (i+j) (v++w) := by
  unfold TagChunks at *
  rw [a,← e,List.append_assoc,← List.drop_drop,← List.map_append,List.take_append_drop]

theorem TagChunks.done (a : TagChunks L i v) (h : L.length=i) : L.map shortKey=v := by
  simpa only [TagChunks,List.drop_eq_nil_of_le h.le,List.map_nil,List.append_nil] using a


section
variable {H : List Pt} {X Y R : List Panel} {z : Bool} {u : List ℤ}

def TagPanel (z : Bool) (H : List Pt) (X R : List Panel) (u : List ℤ) :=
  (layouts z H X R).map shortKey=u

theorem TagPanel.add (a : TagPanel z H X R u) (b : TagPanel z H Y R v) :
    TagPanel z H (X++Y) R (u++v) := by
  unfold TagPanel layouts at *
  rw [List.flatMap_append,List.map_append,a,b]


theorem TagPanel.make (a : TagPanel z H X R u) (v : SoundStock k (layouts z H X R)) :
    Tagged (layouts z H X R) u k := ⟨v,a⟩

end
end Grow
end Hex.Honey
