import TagPanel
import PartitionTags

/-! The layout, length, geometric comparison and separation checks
compose over a disjoint range of indices on the first panel. -/
namespace Hex.Honey.Grow
set_option autoImplicit false

theorem review_append {α β : Type} {p : α → β → Bool} {s t : List α} {u v : List β}
    (a : review p s u=true) (b : review p t v=true) : review p (s++t) (u++v)=true := by
  induction s generalizing u with
  | nil => cases u <;> simp_all [review]
  | cons x s ih =>
    cases u with
    | nil => contradiction
    | cons y u =>
      simp only [review,Bool.and_eq_true] at a
      simp only [List.cons_append,review,a.1,Bool.true_and,ih a.2]

variable {w : Bool} {H : List Pt} {L M R : List Panel}
variable {v z : List ℤ} {a b : Buck 6} {m n k : ℕ}

structure Booklet (w : Bool) (H : List Pt) (L R : List Panel) (v : List ℤ)
    (a : Buck 6) (n : ℕ) : Prop where
  chart : TagPanel w H L R v
  valid : ∃ D, certified L R D=true
  route : Buck.split 22 6 v=a
  size : v.length=n

theorem Booklet.add (p : Booklet w H L R v a m) (q : Booklet w H M R z b n) :
    Booklet w H (L++M) R (v++z) (Buck.join 6 a b) (m+n) := by
  obtain ⟨D,d⟩ := p.valid
  obtain ⟨E,e⟩ := q.valid
  exact ⟨p.chart.add q.chart,⟨D++E,review_append d e⟩,Buck.add p.route q.route,
    by rw [List.length_append,p.size,q.size]⟩

theorem Booklet.cover (p : Booklet w H L R v a n) {s t : Seat} {X Y : Stock}
    (l : Accepts H s X L) (r : Accepts H t Y R) (u : CanSwap w H L R) :
    JoinsAt (layouts w H L R) H s t X Y := by
  obtain ⟨_,d⟩ := p.valid
  exact JoinsAt.of_matrix l r d u

structure LabelBook (S : Stock) (v : List ℤ) (a : Buck 6) (n : ℕ) : Prop where
  chart : Tagged S v 11
  route : Buck.split 22 6 v=a
  size : v.length=n

theorem Booklet.book (p : Booklet w H L R v a n) (h : SoundStock 11 (layouts w H L R)) :
    LabelBook (layouts w H L R) v a n := ⟨p.chart.make h,p.route,p.size⟩

variable {S T : Stock}

theorem LabelBook.add (p : LabelBook S v a m) (q : LabelBook T z b n) :
    LabelBook (S++T) (v++z) (Buck.join 6 a b) (m+n) :=
  ⟨p.chart.add q.chart,Buck.add p.route q.route,by rw [List.length_append,p.size,q.size]⟩

theorem LabelBook.complete (p : LabelBook S v a n) (b : Buck.distinct 6 a)
    (h : ∀ A, Optimal A 11 → Within S A) : Catalogue S 11 n :=
  p.chart.complete (Buck.check p.route b) p.size h

end Hex.Honey.Grow
