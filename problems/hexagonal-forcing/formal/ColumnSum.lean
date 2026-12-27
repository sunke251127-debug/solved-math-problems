import AxialSpan

/-! Separate ends by a modular sum over cells. Only equality of sets
implies equality of sums. No assumption about collision resistance,
digits, or carry sizes is used. -/
namespace Hex.Honey.Series
open Finset

def pack (p : Pt) : ℕ := (p.2+50).toNat * 4096^(-p.1).toNat
def stamp (A : Finset Pt) (f : Pt → Pt := id) := ∑ p ∈ A, pack (f p)

structure Label where
  w : ℤ
  d : ℤ
  low : ℤ
  front : ℕ
  back : ℕ
  deriving DecidableEq

def Plate.tag (P : Plate) : Label :=
  ⟨P.w,P.d,P.low,stamp P.body,stamp P.body (reflectAt P.low)⟩

def Label.modulus (s t : Label) := 4096^(min s.w t.w).toNat

def Label.split (s t : Label) : Prop := s.front % s.modulus t ≠ t.front % s.modulus t

def Label.skew (s t : Label) : Prop :=
  (s.w=t.w ∧ t.d < s.low+s.w-s.d) ∨ s.back % s.modulus t ≠ t.front % s.modulus t

instance (s t : Label) : Decidable (s.split t) := by unfold Label.split;infer_instance
instance (s t : Label) : Decidable (s.skew t) := by unfold Label.skew;infer_instance

variable {P Q : Plate} {r h : ℕ} {A C : Finset Pt} {w d l u v t : ℤ}

theorem Guard.portion (g : Guard P r true) (a : Framed A w d l)
    {z : ℤ} (sm : z ≤ P.w) {f : Pt → Pt} (sf : ∀ x, (f x).1=x.1) :
    stamp (P.put A) f % 4096^z.toNat = stamp P.body f % 4096^z.toNat := by
  have left (p : Pt) (h : p ∈ A.image (· - P.exit)) : p.1 ≤ -P.w := by
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    have t := (a.bound x m).2.1
    simp only [Prod.fst_sub,Plate.exit]
    omega
  have j : Disjoint P.body (A.image (· - P.exit)) :=
    disjoint_left.mpr (fun _ m n => (g.cut m).not_ge (left _ n))
  have h : 4096^z.toNat ∣ ∑ p ∈ A.image (· - P.exit), pack (f p) := by
    apply dvd_sum
    intro p m
    have t := left _ m
    unfold pack
    rw [sf]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  obtain ⟨q,e⟩ := h
  unfold stamp Plate.put
  rw [sum_union j,e,Nat.add_mul_mod_self_left]

theorem Guard.separate (g : Guard P r true) (j : Guard Q h true)
    (a : Framed A w d l) (b : Framed C u v t) (s : P.tag.split Q.tag) :
    P.put A ≠ Q.put C := by
  intro p
  apply s
  change stamp P.body % 4096^(min P.w Q.w).toNat = stamp Q.body % 4096^(min P.w Q.w).toNat
  rw [← g.portion a (min_le_left ..) (f:=id) (fun _ => rfl),
    ← j.portion b (min_le_right ..) (f:=id) (fun _ => rfl),p]

theorem Guard.oblique (g : Guard P r true) (j : Guard Q h true)
    (a : Framed A w d l) (b : Framed C u v t) (s : P.tag.skew Q.tag) :
    Q.put C ≠ (P.put A).image (reflectAt P.low) := by
  intro p
  rcases s with ⟨x,y⟩|z
  · change P.w=Q.w at x
    change Q.d < P.low+P.w-P.d at y
    have m : (-P.w,P.d) ∈ P.put A := by
      apply mem_put.mpr
      right
      simpa [Plate.exit] using a.last
    have q := mem_image_of_mem (reflectAt P.low) m
    rw [← p,mem_put] at q
    rcases q with q|q
    · have v := j.cut q
      simp only [reflectAt] at v
      omega
    have o := (b.bound _ q).2.2.2.2.2.2
    simp only [reflectAt,Prod.fst_add,Prod.snd_add,Plate.exit] at o
    have := (o (by omega)).2
    omega
  apply z
  change stamp P.body (reflectAt P.low) % 4096^(min P.w Q.w).toNat = stamp Q.body % 4096^(min P.w Q.w).toNat
  rw [← g.portion a (min_le_left ..) (f:=reflectAt P.low) (fun _ => rfl),
    ← j.portion b (min_le_right ..) (f:=id) (fun _ => rfl),p]
  have inj : Function.Injective (reflectAt P.low) :=
    Function.LeftInverse.injective (reflect_twice P.low)
  rw [stamp,stamp,sum_image inj.injOn]
  rfl

end Hex.Honey.Series
