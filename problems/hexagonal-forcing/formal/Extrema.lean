import Basics
namespace Hex
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {f : β → Bool}

structure OrderLaw (r : β → β → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ x y z, r x y → r y z → r x z
  anti : ∀ {x y}, r x y → r y x → x=y

def Rev (r : β → β → Prop) := fun x y => r y x
def First (r : β → β → Prop) (x : β) := ∀ y, r y x → y=x

theorem OrderLaw.dual (h : OrderLaw r) : OrderLaw (Rev r) :=
  ⟨h.refl,fun _ _ _ a b => h.trans _ _ _ b a,fun a b => h.anti b a⟩

variable [Fintype β]

theorem OrderLaw.pick (h : OrderLaw r) (P : β → Prop) {x : β} (p : P x) :
    ∃ y, P y ∧ r y x ∧ ∀ z, P z → r z y → z=y := by
  let B (a : β) := univ.filter (fun t => r t a)
  let S := univ.filter (fun t => P t ∧ r t x)
  have mem {t} : t ∈ S ↔ P t ∧ r t x := by simp [S]
  obtain ⟨y,m,k⟩ := exists_min_image S (fun t => (B t).card)
      ⟨x,mem.mpr ⟨p,h.refl x⟩⟩
  obtain ⟨a,b⟩ := mem.mp m
  refine ⟨y,a,b,fun z pz zy => ?_⟩
  have sub : B z ⊆ B y :=
    fun u hu => mem_filter.mpr ⟨mem_univ _,h.trans _ _ _ (mem_filter.mp hu).2 zy⟩
  have e := eq_of_subset_of_card_le sub (k z (mem.mpr ⟨pz,h.trans _ _ _ zy b⟩))
  have yz : y ∈ B z := e ▸ (mem_filter.mpr ⟨mem_univ y,h.refl y⟩ : y ∈ B y)
  exact h.anti zy (mem_filter.mp yz).2

noncomputable def minima (r : β → β → Prop) := univ.filter (First r)
@[simp] theorem mem_minima {x : β} : x ∈ minima r ↔ First r x := by simp [minima]
theorem OrderLaw.ancestor (h : OrderLaw r) (x : β) : ∃ y ∈ minima r, r y x := by
  obtain ⟨y,_,a,b⟩ := h.pick (fun _ => True) (x:=x) trivial
  exact ⟨y,mem_minima.mpr (fun _ => b _ trivial),a⟩

/-- An extremal 1 or 0 of a given state. -/
def firstOn (r : β → β → Prop) (f : β → Bool) (x : β) :=
  f x=true ∧ ∀ y, f y=true → r y x → y=x

def essential (r : β → β → Prop) (f : β → Bool) (x : β) :=
  firstOn r f x ∨ firstOn (Rev r) (fun y => !f y) x

noncomputable def pins (r : β → β → Prop) (f : β → Bool) : Finset β := univ.filter (essential r f)
@[simp] theorem mem_pins {x} : x ∈ pins r f ↔ essential r f x := by simp [pins]

omit [Fintype β] in
theorem hit_first {S : Finset β} (leg : OrderStates r f)
    (h : Identifies (OrderStates r) f S) {x} (a : firstOn r f x) : x ∈ S := by
  by_contra n
  let g := fun y => if y=x then false else f y
  have ok : OrderStates r g := by
    intro i j e v
    by_cases ix : i=x
    · simp [g,ix] at v
    have fi : f i=true := by simpa [g,ix] using v
    have jx : j ≠ x := by
      intro t
      exact ix (a.2 i fi (t ▸ e))
    simpa [g,jx] using leg i j e fi
  have valid : Agrees S f g := by
    intro y m
    have ne : y ≠ x := by rintro rfl;exact n m
    simp [g,ne]
  have bad := congrFun (h _ ok valid) x
  simp [g,a.1] at bad

omit [Fintype β] in
theorem dual_pins {S : Finset β} (h : Identifies (OrderStates r) f S) :
    Identifies (OrderStates (Rev r)) (fun y => !f y) S := by
  intro g hg eq
  have u := h (fun t => !g t) (order_dual hg) (by
    intro v m
    have t := eq v m
    simp [← t])
  funext v
  have m := congrFun u v
  rw [← m]
  simp

theorem OrderLaw.pin_iff (h : OrderLaw r) (leg : OrderStates r f) (S : Finset β) :
    Identifies (OrderStates r) f S ↔ pins r f ⊆ S := by
  constructor
  · intro u v m
    exact (mem_pins.mp m).elim (hit_first leg u) (hit_first (order_dual leg) (dual_pins u))
  · intro sub g hg eq
    funext x
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro gx
      by_contra n
      have nt : (!f x)=true := by simp [Bool.eq_false_iff.mpr n]
      obtain ⟨y,a,b,c⟩ := h.dual.pick (fun v => (!f v)=true) nt
      have q := eq y (sub (mem_pins.mpr (.inr ⟨a,c⟩)))
      have z : g y=true := hg x y b gx
      have u : (!f y)=true := a
      rw [q,z] at u
      contradiction
    · intro fx
      obtain ⟨y,a,b,c⟩ := h.pick (fun v => f v=true) fx
      have q := eq y (sub (mem_pins.mpr (.inl ⟨a,c⟩)))
      exact hg y x b (q.symm.trans a)

theorem OrderLaw.first_bound (h : OrderLaw r) {k} (lo : Lower (OrderStates r) k) :
    k ≤ (minima r).card := by
  apply lo (fun _ => true) (fun _ _ _ => id)
  intro g hg eq
  funext x
  obtain ⟨y,a,b⟩ := h.ancestor x
  exact hg y x b (eq y a).symm
end Hex
