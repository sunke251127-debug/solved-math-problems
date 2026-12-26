import Star
/-! Counting edges by endpoint colour. -/
namespace Hex.Honey
open Finset
def endAt (c : Bool) : Seg → V := if c then net.left else net.right
def colour (S : Finset V) (c : Bool) := S.filter (fun v => v.1=c)
def load (E : Finset Seg) (S : Finset V) (c : Bool) := E.filter (fun e => endAt c e ∈ S)
variable {E : Finset Seg} {S : Finset V} {e : Seg} {c : Bool} {v : V}

@[simp] theorem end_b (e : Seg) : endAt true e=net.left e := rfl
@[simp] theorem end_w (e : Seg) : endAt false e=net.right e := rfl
@[simp] theorem end_flag (c : Bool) (e : Seg) : (endAt c e).1=c := by cases c <;> rfl
theorem end_hit (c : Bool) (e : Seg) : net.hit (endAt c e) e := by
  cases c
  · exact .inr rfl
  · exact .inl rfl

theorem hit_eq (a : v.1=c) (e : Seg) : net.hit v e ↔ endAt c e=v := by
  refine ⟨?_,fun eq => eq ▸ end_hit c e⟩
  rintro (rfl|rfl) <;> subst c <;> rfl

theorem in_colour : v ∈ colour S c ↔ v ∈ S ∧ v.1=c := mem_filter
theorem in_load : e ∈ load E S c ↔ e ∈ E ∧ endAt c e ∈ S := mem_filter
theorem load_card (E : Finset Seg) (S : Finset V) (c : Bool) :
    (load E S c).card = ∑ v ∈ colour S c, net.degree E v := by
  have sub : Set.MapsTo (endAt c) (↑(load E S c)) (↑(colour S c)) :=
    fun e m => in_colour.mpr ⟨(in_load.mp m).2,end_flag ..⟩
  rw [card_eq_sum_card_fiberwise sub]
  refine sum_congr rfl fun v a => ?_
  obtain ⟨m,g⟩ := in_colour.mp a
  unfold Net.degree
  congr 1
  ext e
  rw [mem_filter,in_load,mem_filter,hit_eq g]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ m⟩,h.2⟩⟩

theorem load_regular {n : ℕ} (h : ∀ v ∈ S, net.degree E v=n) (c : Bool) :
    (load E S c).card = (colour S c).card * n := by
  rw [load_card,sum_congr rfl (fun v a => h v (in_colour.mp a).1),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem load_eq (h : ∀ e ∈ E, net.left e ∈ S ↔ net.right e ∈ S) :
    load E S true = load E S false := by
  ext e
  rw [in_load,in_load,end_b,end_w]
  exact and_congr_right (h e)

theorem colour_eq (h : ∀ e ∈ E, net.left e ∈ S ↔ net.right e ∈ S)
    (t : ∀ v ∈ S, net.degree E v=1) :
    (colour S true).card=(colour S false).card := by
  have a := congrArg Finset.card (load_eq h)
  simpa only [load_regular t,mul_one] using a

theorem colour_split (S : Finset V) :
    (colour S true).card+(colour S false).card=S.card := by
  have z := card_filter_add_card_filter_not (s:=S) (fun v : V => v.1=true)
  simpa only [colour,Bool.not_eq_true] using z

theorem load_all (A : Finset Pt) (c : Bool) :
    load (edges A) (verts A) c=edges A := by
  ext e
  rw [in_load,and_iff_left_iff_imp]
  intro m
  exact (v_iff ..).mpr ⟨e,m,end_hit ..⟩
end Hex.Honey
