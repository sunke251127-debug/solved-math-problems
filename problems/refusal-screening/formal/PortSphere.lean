import PortPower
import Mathlib.Data.ZMod.Basic

/-! An elementary finite form of the classical equal-norm construction of
Behrend. No asymptotic or analytic estimate is used here. -/
namespace Screening.Ports
open Finset
abbrev Box (m d : ℕ) := Fin d → Fin m
abbrev Ambient (m d : ℕ) := Fin d → ZMod (2*m)

variable {m d : ℕ}

def sq (x : Box m d) := ∑ i, (x i).val ^ 2

def level (x : Box m d) : Fin (d*m^2+1) := by
  refine ⟨sq x, Nat.lt_succ_of_le ?_⟩
  calc
    sq x ≤ ∑ _ : Fin d, m^2 :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt.le _
    _ = _ := by simp

def layer (s : Fin (d*m^2+1)) : Finset (Box m d) :=
  univ.filter (fun x => level x = s)

theorem sphereSize (m d : ℕ) :
    ∃ s : Fin (d*m^2+1), m^d ≤ (d*m^2+1) * (layer (m:=m) (d:=d) s).card := by
  obtain ⟨s,_,maxi⟩ := exists_max_image (univ : Finset (Fin (d*m^2+1)))
    (fun z => (layer (m:=m) (d:=d) z).card) univ_nonempty
  refine ⟨s,?_⟩
  calc
    m^d = (univ : Finset (Box m d)).card := by simp [Box]
    _ = ∑ z : Fin (d*m^2+1), (layer (m:=m) (d:=d) z).card :=
      card_eq_sum_card_fiberwise (f:=@level m d) (fun x _ => by simp)
    _ ≤ ∑ _ : Fin (d*m^2+1), (layer (m:=m) (d:=d) s).card := sum_le_sum maxi
    _ = _ := by simp

lemma convexNat (a b c : ℕ) (h : a+b=c+c) :
    c^2+c^2 ≤ a^2+b^2 ∧ (c^2+c^2 = a^2+b^2 → a=c ∧ b=c) := by
  by_cases t : a=c
  · have t' : b=c := by omega
    simp [t,t']
  · have r : c^2+c^2 < a^2+b^2 := by
      rcases lt_or_gt_of_ne t with k|k
      · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le k.le
        have xb : b = a+x+x := by omega
        rw [xb]
        have p : 1 ≤ x := by omega
        nlinarith
      · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le k.le
        have xc : c = b+x := by omega
        rw [xc]
        have p : 1 ≤ x := by omega
        nlinarith
    exact ⟨r.le,fun e => False.elim (r.ne e)⟩

lemma straight {x y z : Box m d} (hx : sq x = sq z) (hy : sq y = sq z)
    (h : ∀ i, (x i).val + (y i).val = (z i).val + (z i).val) : x=z ∧ y=z := by
  have a (i : Fin d) := convexNat _ _ _ (h i)
  have eq : ∀ i, (x i).val=(z i).val ∧ (y i).val=(z i).val := by
    intro i
    apply (a i).2
    refine (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => (a j).1)).mp ?_ i (mem_univ _)
    simp only [sum_add_distrib]
    unfold sq at hx hy
    rw [hx,hy]
  exact ⟨funext fun i => Fin.ext (eq i).1,funext fun i => Fin.ext (eq i).2⟩

def embed (x : Box m d) : Ambient m d := fun i => ((x i).val : ZMod (2*m))

lemma noWrap {x y z : Box m d} (h : embed x + embed y = embed z + embed z)
    (i : Fin d) : (x i).val + (y i).val = (z i).val + (z i).val := by
  have t := congrFun h i
  simp only [Pi.add_apply,embed,←Nat.cast_add] at t
  have p := congrArg ZMod.val t
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at p
  exact p

theorem progression {s : Fin (d*m^2+1)} {x y z : Box m d}
    (a : level x = s) (b : level y = s) (c : level z = s)
    (h : embed x + embed y = embed z + embed z) : x=z ∧ y=z :=
    straight (congrArg Fin.val (a.trans c.symm))
      (congrArg Fin.val (b.trans c.symm)) (noWrap h)

def sphereScheme (m d : ℕ) (s : Fin (d*m^2+1)) :
    Scheme (Ambient m d) ↥(layer (m:=m) (d:=d) s) := by
  refine fromAP (fun x => embed x.val) ?_ ?_
  · intro x y h
    exact Subtype.ext (progression (mem_filter.mp x.property).2 (mem_filter.mp x.property).2
      (mem_filter.mp y.property).2 (congrArg (fun t => t+t) h)).1
  · intro x y z h
    have l := progression (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
      (mem_filter.mp z.property).2 h
    exact ⟨Subtype.ext l.1,Subtype.ext l.2⟩

theorem largeMatching (m d : ℕ) [NeZero m] :
    ∃ X : Finset (Box m d), Nonempty (Scheme (Ambient m d) ↥X) ∧
      Fintype.card (Ambient m d)=(2*m)^d ∧ m^d ≤ (d*m^2+1)*X.card := by
  obtain ⟨s,e⟩ := sphereSize m d
  exact ⟨_,⟨sphereScheme m d s⟩,by simp [Ambient,ZMod.card],e⟩
end Screening.Ports
