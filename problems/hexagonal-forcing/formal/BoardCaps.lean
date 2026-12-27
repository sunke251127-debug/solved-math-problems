import PanelFit
import ForkCap
import Sandwich

/-! A pair of boards simultaneously bounds pin cost from below and
the number of maximum independent sets from above. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ} {S T Z : Stock} {v : List ℤ}

def BoardCaps (s : Seat) (b : ℕ) (L : List Panel) :=
  ∀ x ∈ L, ArmCap (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem BoardCaps.add {i u v : ℕ} (q : ArmCap basePair.toFinset X.toFinset true b)
    (a : BoardCaps s b L) : BoardCaps s b (⟨turned s X,i,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem BoardCaps.nil (s : Seat) (b : ℕ) : BoardCaps s b [] := by simp [BoardCaps]

def Less (m : ℕ) (S : Stock) := ∀ B ∈ S, (maxima B.toFinset).card ≤ m

theorem Less.add (u : Less m S) (v : Less m T) : Less m (S++T) :=
  fun B x => (List.mem_append.mp x).elim (u B) (v B)

theorem Less.weaken (u : Less m S) (r : m≤n) : Less n S := fun B x => (u B x).trans r

theorem volume_layout (w : Bool)
    (g : Central H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (l : Board H s b n L) (r : Board H t c m R)
    (e : PostCap H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2))
    (p : BoardCaps s b L) (q : BoardCaps t c R) :
    Less (420*2^(b+c)) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  rw [List.toFinset_append,List.toFinset_append]
  exact e.bound g (l.fit _ i) (r.fit _ j) (l.far i) (r.far j) ab (p _ i) (q _ j)

theorem IdentifiesList.joint {L : Stock} {a : List ℤ} (h : IdentifiesList L a k)
    (d : a.Nodup) (e : a.length=n) (r : 1≤k) (z : Less (J k) L)
    (c : ∀ A, JointOptimal A k → Within L A) : JointCatalogue L k n := by
  have nd : (L.map localKey).Nodup := h.key.symm ▸ d
  refine ⟨by rw [← h.key,List.length_map] at e;exact e,fun _ v => ⟨(h.valid _ v).1,
      (z _ v).antisymm (J_le r (h.valid _ v).1)⟩,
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
  exact convey_joint u ⟨(h.valid _ (List.get_mem L i)).1,(z _ (List.get_mem L i)).antisymm
    (J_le r (h.valid _ (List.get_mem L i)).1)⟩

end Hex.Honey.Grow
