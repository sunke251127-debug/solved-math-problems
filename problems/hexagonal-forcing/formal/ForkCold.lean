import CountDesk

/-! A pair of pin witnesses can exclude simultaneous sharing.
A fork either rules out its left mark or its right mark. The leaves
certify counts on larger inactive sets than those really shared. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
set_option autoImplicit false
variable {m n k b : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}
variable {A : List Pt} {H : List (CountRow m)}

def clashes (n : ℕ) (L : List Tag) (x y : Fin m × Bool) : Prop :=
  x.1 ≠ y.1 ∧ ∃ v ∈ L, v.a.testBit x.1.val ≠ x.2 ∧ v.b.testBit x.1.val=true ∧
    v.a.testBit y.1.val ≠ y.2 ∧ v.b.testBit y.1.val=true ∧ pop v.b m ≤ n+1

instance (n L) (x y : Fin m × Bool) : Decidable (clashes n L x y) := by
  unfold clashes
  infer_instance

theorem Sheet.excludes (a : Sheet R n L P) (K : D.Key i R.rel c)
    (d : D.Separated) (hk : 3 ≤ k) (v : Optimal D.A k) (z : (n:ℤ) ≤ D.target i)
    (p : t ∈ D.joint i) (q : u ∈ D.joint i) : ¬clashes n L (K.flag t) (K.flag u) := by
  rintro ⟨ne,row,h,l,g,r,w,num⟩
  have o := Tag.order (a.ok row h)
  obtain ⟨s,b,e⟩ := K.fromLocal _ o
  have ban (t) (m : t ∈ D.joint i) (x : ¬Lit (value _ row.a) (K.flag t)) :
      (K.flag t).1 ∉ (D.paySet i s).image K.slot := by
    have j := (D.near ..).mpr (D.at_joint.mp m).1
    intro c'
    obtain ⟨y,me,eq⟩ := mem_image.mp c'
    have y' : t.val ∈ D.paySet i s := (K.inj _ (D.pay_pin me).1 _ j eq) ▸ me
    have bit := ((D.mem_paySet.mp y').2.resolve_left fun k => D.joint_shared m k.1).1
    have lit := (D.side_eq d (D.gate t)).mp bit
    rw [e _ j] at lit
    apply x
    change value _ row.a (K.slot t.val)=recolour c (D.hue t.val)
    rw [lit,recolour_twice]
  have f := D.pay_price hk v i s (fun x _ y _ => b x y)
  have sub : (D.paySet i s).image K.slot ⊆
      ((pins R.rel (value m row.a)).erase (K.flag t).1).erase (K.flag u).1 := by
    intro y j
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,K.pay_pin_map b o e j⟩⟩
    · exact fun a => ban u q r (a ▸ j)
    exact fun a => ban t p l (a ▸ j)
  have cnt := card_le_card sub
  rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1),
    Tag.pins_eq (a.ok row h) a.legal,
    card_erase_of_mem (mem_erase.mpr ⟨ne.symm,at_bit.mpr w⟩),card_erase_of_mem (at_bit.mpr g),
    pop_decode] at cnt
  have two : 2 ≤ pop row.b m := by
    rw [← pop_decode]
    exact (card_pair ne).ge.trans (card_le_card (insert_subset (at_bit.mpr g)
      (singleton_subset_iff.mpr (at_bit.mpr w))))
  omega

inductive Fork (m : ℕ)
  | stop
  | cut (x y : Fin m × Bool) (left right : Fork m)

def Fork.test (H : List (CountRow m)) (L : List Tag) (n b : ℕ) :
    Fork m → List (Fin m × Bool) → Bool
  | .stop,Q => decide (b ≤ Matrix.lookupMass H (slotMask Q))
  | .cut x y l r,Q => decide (clashes n L x y) &&
    test H L n b l (Q.filter (· != x)) && test H L n b r (Q.filter (· != y))

theorem Desk.split (a : Desk A R H) (sh : Sheet R n L P) (K : D.Key i R.rel c)
    (d : D.Separated) (hk : 3 ≤ k) (v : Optimal D.A k) (z : (n:ℤ) ≤ D.target i)
    (F : Fork m) (f : F.test H L n b P=true) : b ≤ (D.cold i).card := by
  have main (T : Fork m) (Q : List (Fin m × Bool))
      (h : ∀ t ∈ D.joint i, K.flag t ∈ Q) (g : T.test H L n b Q=true) :
      b ≤ (D.cold i).card := by
    induction T generalizing Q with
    | stop =>
      rw [Fork.test,decide_eq_true_eq] at g
      exact g.trans (a.guard K d (Subset.refl _) h)
    | cut x y l r il ir =>
      rw [Fork.test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
      by_cases s : ∃ t ∈ D.joint i, K.flag t=x
      · obtain ⟨t,m,rfl⟩ := s
        refine ir (Q.filter (· != y)) (fun u j => List.mem_filter.mpr ⟨h u j,bne_iff_ne.mpr ?_⟩) g.2
        intro e
        subst y
        exact sh.excludes K d hk v z m j g.1.1
      refine il (Q.filter (· != x)) (fun t m => List.mem_filter.mpr ⟨h t m,bne_iff_ne.mpr ?_⟩) g.1.2
      exact fun e => s ⟨t,m,e⟩
  exact main F P (fun _ => sh.flag K hk v z) f

def ColdRule (A : List Pt) (n b : ℕ) : Prop :=
  ∀ {D : World} {k} {i : D.Area}, 3 ≤ k → Optimal D.A k → (n:ℤ) ≤ D.target i →
    (D.sector i).Compact → Congruent A.toFinset (D.clip i) → b ≤ (D.cold i).card

theorem Desk.cold (a : Desk A R H) (L : List Tag) (P : List (Fin m × Bool))
    (T : Fork m) (safe : ∀ v ∈ L, v.safe R) (keep : sweep R n L P)
    (g : T.test H L n b P=true) : ColdRule A n b := by
  intro D k i hk v z h eq
  obtain ⟨_,F,y⟩ := eq
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  have d := D.separated (show 2 ≤ k by omega)
    (show Lower (OrderStates D.le) k from v.2.2.1 ▸ D.firm (witness_iff D.A))
  exact a.split ⟨a.legal,safe,keep⟩ K d hk v z T g

end Hex.Honey.Charge
