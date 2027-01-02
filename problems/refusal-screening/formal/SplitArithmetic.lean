import SplitBill
import SplitPortions

/-! From the twelve validated regions to all row prices, with the unique zero. -/
namespace Screening.Split.Packet

open Direct

def Complete := ∀ (b : Band) (o : Bool), Passed (test b o)

theorem Complete.good (c : Complete) (b : Band) (o : Bool) (p : Env ℕ) :
    Good b (data rat b o (rat ∘ p)) := by
  obtain ⟨d,h⟩ := c b o
  exact sound (valid b o) d h p

def parameters (a b c d e f : ℕ) : Env ℕ
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f

theorem all_inputs (c : Complete) (a : Setting) {x y u v h n : ℕ}
    (hx : u ≤ x+1) (eq : u+(y+1)=v+(x+1)) (hp : 1 ≤ h) :
    Good a.b ⟨x,y,u,v,h,n,a.l,a.d⟩ := by
  obtain ⟨i,hl,hd⟩ := a.lay.parameters
  obtain _|h := h
  · omega
  by_cases b : u ≤ x
  · let z := x-u
    have e : u+z=x := by unfold z;omega
    have g : v+z=y := by unfold z;omega
    have p := c.good a.b true (parameters h n u v z i)
    simp only [data,parameters,Function.comp_apply,ite_true] at p
    simpa only [rat,hl,hd,Nat.cast_add,Nat.cast_succ,Nat.cast_zero,zero_add,
      show (u:ℚ)+z=x by exact_mod_cast e,show (v:ℚ)+z=y by exact_mod_cast g] using p
  have ux : u=x+1 := by omega
  have vy : v=y+1 := by omega
  have p := c.good a.b false (parameters h n x y i 0)
  simp only [data,parameters,Function.comp_apply,Bool.false_eq_true,ite_false] at p
  simpa only [rat,hl,hd,ux,vy,Nat.cast_add,Nat.cast_succ,Nat.cast_zero,zero_add] using p

theorem one_layout {b : Band} {l d : ℕ} (a : Layout b l d) (e : d=1) :
    b = Band.one ∧ l=2 := by
  cases b <;> simp only [Layout] at a <;> first | exact ⟨rfl,a.1⟩ | exfalso; omega

theorem Setting.zero_budget (a : Setting) (tt : a.t=4) (ss : a.s=2) (dd : a.d=1) :
    budget a.rates a.t a.s 2 2 2 2 3=0 := by
  obtain ⟨bo,lo⟩ := one_layout a.lay dd
  have mm : a.m=0 := by have := a.ml;omega
  simp only [budget,plain,slope,Setting.rates,Setting.R,Setting.G,Setting.J,Setting.Z,
    Setting.rule,tt,ss,dd,bo,lo,mm]
  decide +kernel

theorem prices (c : Complete) (a : Setting) : Prices a.rates a.t a.s := by
  refine ⟨a.fits,?_⟩
  intro X Y u v h xp yp ux vy eq hp ht
  obtain _|x := X
  · omega
  obtain _|y := Y
  · omega
  let n := a.t-(h+1)
  have qt : h+n+1=a.t := by unfold n;omega
  have g := all_inputs (n:=n) c a ux eq hp
  rcases g with low|origin|pos
  · have b : 3 ≤ h+n := by have := a.ht;omega
    change (h:ℚ)+n<3 at low
    exact False.elim (low.not_ge (by exact_mod_cast b))
  · simp only [Origin] at origin
    norm_cast at origin
    obtain ⟨rfl,rfl,rfl,rfl,rfl,nt,dt⟩ := origin
    have tt : a.t=4 := by omega
    have ss : a.s=2 := by have := a.td;omega
    constructor
    · simpa using (a.zero_budget tt ss dt).le
    intro _
    exact ⟨tt,ss,rfl,rfl,by norm_num,by norm_num,by norm_num⟩
  · have e := a.price hp qt ux vy pos
    exact ⟨e.le,fun z => (e.ne z).elim⟩

theorem every_price (c : Complete) (t s : ℕ) (ht : 4 ≤ t) (hs : t ≤ 2*s) :
    ∃ r, Prices r t s := by
  let d := 2*s+1-t
  let m := best t s-1
  have pd : 1 ≤ d := by unfold d;omega
  obtain ⟨b,l,lay⟩ := layout_exists pd
  let a : Setting := ⟨b,l,d,t,m,s,lay,ht,pd,by unfold d;omega,
    by unfold m best;omega,by unfold d m best;omega,by unfold d m best;omega⟩
  exact ⟨a.rates,prices c a⟩

end Screening.Split.Packet
