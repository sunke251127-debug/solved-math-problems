import BodyRoom
import PathFringe12

/-! Reuse the centre and leaf certificates. At the free port a canonical orientation has cost k + m. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}

variable {H J X Y : List Pt} {k n m : ℕ} {T : Link} {t u : Seat} {b : Bool}


theorem BodyCost.assemble (p : Central H.toFinset (Seat.cap s).toFinset
    (Seat.cap t).toFinset (tint s.2) (tint t.2) k)
    (q : Limb basePair.toFinset Y.toFinset true m)
    (r : ∀ a ∈ without H (Seat.cap t), ∀ b ∈ turned t Y, ¬(a=b ∨ Adj a b))
    (g : Pose) (w : same ((H++turned t Y).map g.map) (basePair++X)=true)
    (v : same ((Seat.cap s).map g.map) basePair=true)
    (c : recolour (!tint g.turn) (tint s.2)=true) : BodyCost X (k+m) := by
  have h := apart_check r
  rw [without_set] at h
  apply BodyCost.pose (s:=s) _ g w v c
  rw [List.toFinset_append]
  exact p.prepare (q.turn t) h

theorem fits_room_check
    (r : ∀ a ∈ without (turned T.side X) [T.side.1], ∀ b ∈ (0::T.room), ¬(a=b ∨ Adj a b)) :
    FitsRoom T X := by
  have h := apart_check r
  rw [without_set,List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at h
  exact h

theorem PathFringe.append {S U V : Stock}
    (a : PathFringe H s t S U) (b : PathFringe H s t S V) : PathFringe H s t S (U++V) := by
  intro X m h
  exact (List.mem_append.mp m).elim (fun i => a X i h) (fun i => b X i h)

theorem TailList.merge {S U V W : Stock} (a : TailList S U) (b : TailList V W) :
    TailList (S++V) (U++W) := by
  intro L p B q h
  apply List.mem_append.mpr
  exact (List.mem_append.mp q).imp (fun m => a L p B m h) (fun m => b L p B m h)

theorem Accepts.merge {U V : Stock} (a : Accepts H s U L) (b : Accepts H s V R) :
    Accepts H s (U++V) (L++R) := by
  intro X i h
  rcases List.mem_append.mp i with e|e
  · obtain ⟨x,u,v⟩ := a X e h
    exact ⟨x,List.mem_append.mpr (.inl u),v⟩
  obtain ⟨x,u,v⟩ := b X e h
  exact ⟨x,List.mem_append.mpr (.inr u),v⟩

end Hex.Honey.Grow
