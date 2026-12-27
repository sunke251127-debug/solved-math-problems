import PanelRows
import AngularList

/-! All surviving choices of attachments give true optima when
their sizes and conditional pin bounds attain the minimum. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

def SoundStock (k : ℕ) (S : Stock) :=
  ∀ B ∈ S, Optimal B.toFinset k ∧ B.Nodup

theorem SoundStock.add {A B : Stock} (u : SoundStock k A) (v : SoundStock k B) :
    SoundStock k (A++B) :=
  fun _ x => (List.mem_append.mp x).elim (u _) (v _)

theorem join_fresh (u : X.Nodup) (v : Y.Nodup) (d : Disjoint X.toFinset Y.toFinset) :
    (X++Y).Nodup := by
  refine List.nodup_append.mpr ⟨u,v,?_⟩
  rintro x i _ j rfl
  exact disjoint_left.mp d (List.mem_toFinset.mpr i) (List.mem_toFinset.mpr j)

theorem sound_layout (w : Bool)
    (g : Central H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (l : Board H s b n L) (r : Board H t c m R) (d : H.Nodup)
    (p : 1≤a+b+c) (e : H.length+n+m=Hex.Honey.H (a+b+c)) :
    SoundStock (a+b+c) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  constructor
  · rw [List.toFinset_append,List.toFinset_append]
    exact g.fork (l.fit _ i) (r.fit _ j) (l.far i) (r.far j) ab p (by
      rw [List.toFinset_card_of_nodup d,l.len i,r.len j,e])
  apply join_fresh (join_fresh d (l.basic _ i).2.1 (l.free i)) (r.basic _ j).2.1
  rw [List.toFinset_append]
  exact disjoint_union_left.mpr ⟨r.free j,ab.disj⟩

theorem SoundStock.slice {A : Stock} (u : SoundStock k A) (j p : ℕ) :
    SoundStock k ((A.drop j).take p) :=
  fun B e => u B (List.mem_of_mem_drop (List.mem_of_mem_take e))

theorem SoundStock.identify {A : Stock} {keys : List ℤ} (u : SoundStock k A)
    (e : A.map localKey=keys) : IdentifiesList A keys k :=
  ⟨u,e⟩

end Hex.Honey.Grow
