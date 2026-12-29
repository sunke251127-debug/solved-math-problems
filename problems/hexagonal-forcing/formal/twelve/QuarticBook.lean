import QuarticProof
import ClassCount

/-! A catalogue entry may record a full rectangular placement
table, split into any number of successive rows. -/
namespace Hex.Honey.Grow
open Quartic
set_option autoImplicit false

variable {w : Bool} {H : List Pt} {L M R : List Panel}
variable {v z : List ℤ} {a b : Buck 6} {m n k f h c d : ℕ}

structure QPage (w : Bool) (H : List Pt) (L R : List Panel) (v : List ℤ)
    (a : Buck 6) (n f h : ℕ) : Prop where
  chart : Measured (layouts w H L R) v f h
  valid : ∃ D, certified L R D=true
  route : Buck.split 25 6 v=a
  size : v.length=n

theorem QPage.add (p : QPage w H L R v a m f h) (q : QPage w H M R z b n c d) :
    QPage w H (L++M) R (v++z) (Buck.join 6 a b) (m+n) (f+c) (h+d) := by
  obtain ⟨D,i⟩ := p.valid
  obtain ⟨E,j⟩ := q.valid
  refine ⟨?_,⟨D++E,review_append i j⟩,Buck.add p.route q.route,
    by rw [List.length_append,p.size,q.size]⟩
  have e : layouts w H (L++M) R=layouts w H L R++layouts w H M R := by
    unfold layouts
    rw [List.flatMap_append]
  rw [e]
  exact p.chart.add q.chart

theorem QPage.cover (p : QPage w H L R v a n f h) {s t : Seat} {X Y : Stock}
    (l : Accepts H s X L) (r : Accepts H t Y R) (u : CanSwap w H L R) :
    JoinsAt (layouts w H L R) H s t X Y := by
  obtain ⟨_,e⟩ := p.valid
  exact JoinsAt.of_matrix l r e u

structure QBook (S : Stock) (k : ℕ) (v : List ℤ) (a : Buck 6) (n f h : ℕ) : Prop where
  valid : SoundStock k S
  chart : Measured S v f h
  route : Buck.split 25 6 v=a
  size : v.length=n

theorem QPage.book (p : QPage w H L R v a n f h) (e : SoundStock k (layouts w H L R)) :
    QBook (layouts w H L R) k v a n f h := ⟨e,p.chart,p.route,p.size⟩

variable {S T : Stock}

theorem QBook.add (p : QBook S k v a m f h) (q : QBook T k z b n c d) :
    QBook (S++T) k (v++z) (Buck.join 6 a b) (m+n) (f+c) (h+d) :=
  ⟨fun X u => (List.mem_append.mp u).elim (p.valid X) (q.valid X),p.chart.add q.chart,
    Buck.add p.route q.route,by rw [List.length_append,p.size,q.size]⟩

theorem QBook.total (p : QBook S k v a n f h) : S.length=n := by
  have e := p.size
  rwa [← p.chart.key,List.length_map] at e

theorem QBook.complete (p : QBook S k v a n f h) (b : Buck.distinct 6 a)
    (e : ∀ A, Optimal A k → Within S A) : Catalogue S k n := by
  have nd := Buck.check p.route b
  rw [← p.chart.key] at nd
  refine ⟨p.total,fun _ x => (p.valid _ x).1,fun A => ⟨fun u => ?_,?_⟩⟩
  · obtain ⟨B,m,y⟩ := e A u
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    refine ⟨i,y,fun j t => ?_⟩
    have q := equal_label (p.valid _ (List.get_mem S j)).2
      (p.valid _ m).2 (t.trans y.symm)
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=j.val) (j:=i.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  rintro ⟨i,u,_⟩
  exact u.convey (p.valid _ (List.get_mem S i)).1

end Hex.Honey.Grow
