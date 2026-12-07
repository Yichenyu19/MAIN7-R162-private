import Main7.EdgeColoring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! PaperLib transfer, Apache-2.0 source:
google-deepmind/formal-papers at 91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Combinatorics/EdgeColoring/Factorization.lean
(blob 8a16bfb22904daed8fe432b533fbfbda73b3d7dd).
We use twice the round index, and remove the zero round. The cancellation
argument is adapted from zmod_two_mul_add_one_cancel_two. All proofs
are independently checked on the frozen A2 Mathlib, without PaperLib axioms. -/

namespace Main7A2.Collab.PaperLibRoundRobin
open Main7
noncomputable section
variable (m : ℕ)

abbrev Carrier := Option (ZMod (2*m+1))

theorem cancel_two {a : ZMod (2*m+1)} (h : (2:ZMod (2*m+1))*a=0) : a=0 := by
  have hinv : ((m+1:ℕ):ZMod (2*m+1))*2=1 := by
    have hc : ((m+1:ℕ):ZMod (2*m+1))*2=((2*m+1+1:ℕ):ZMod (2*m+1)) := by
      push_cast
      ring
    rw [hc,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  calc
    a = 1*a := (one_mul a).symm
    _ = (((m+1:ℕ):ZMod (2*m+1))*2)*a := by rw [hinv]
    _ = ((m+1:ℕ):ZMod (2*m+1))*(2*a) := by rw [mul_assoc]
    _ = 0 := by rw [h,mul_zero]

/-- Twice the round index (zero is the omitted matching). -/
def roundColour : Carrier m → Carrier m → ZMod (2*m+1)
  | none, none => 0
  | none, some x => 2*x
  | some x, none => 2*x
  | some x, some y => x+y

theorem roundColour_symm (x y : Carrier m) : roundColour m x y=roundColour m y x := by
  cases x <;> cases y <;> simp [roundColour,add_comm]

theorem roundColour_row_injective (x y z : Carrier m) (hxy : x≠y) (hxz : x≠z)
    (he : roundColour m x y=roundColour m x z) : y=z := by
  rcases x with _|x
  · rcases y with _|y
    · exact (hxy rfl).elim
    · rcases z with _|z
      · exact (hxz rfl).elim
      · change 2*y=2*z at he
        have h : (2:ZMod (2*m+1))*(y-z)=0 := by linear_combination he
        exact congrArg some (sub_eq_zero.mp (cancel_two m h))
  · rcases y with _|y
    · rcases z with _|z
      · rfl
      · change 2*x=x+z at he
        have h : x=z := by linear_combination he
        exact (hxz (congrArg some h)).elim
    · rcases z with _|z
      · change x+y=2*x at he
        have h : x=y := by linear_combination -he
        exact (hxy (congrArg some h)).elim
      · change x+y=x+z at he
        exact congrArg some (add_left_cancel he)

def zeroPartner : Carrier m → Carrier m
  | none => some 0
  | some x => if x=0 then none else some (-x)

theorem zeroPartner_of_zero_colour (x y : Carrier m) (hxy : x≠y)
    (hz : roundColour m x y=0) : zeroPartner m x=y := by
  rcases x with _|x
  · rcases y with _|y
    · exact (hxy rfl).elim
    · change 2*y=0 at hz
      have h := cancel_two m hz
      simp [zeroPartner,h]
  · rcases y with _|y
    · change 2*x=0 at hz
      have h := cancel_two m hz
      simp [zeroPartner,h]
    · change x+y=0 at hz
      have h : -x=y := by linear_combination -hz
      have hx : x≠0 := by
        intro h0
        have hy : y=0 := by simpa [h0] using hz
        exact hxy (congrArg some (h0.trans hy.symm))
      simp [zeroPartner,hx,h]

def colourIndex (a : ZMod (2*m+1)) (ha : a≠0) : Fin (2*m) :=
  ⟨a.val-1,by
    have hp := ZMod.val_lt a
    have hn : a.val≠0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
    omega⟩

theorem colourIndex_injective {a b : ZMod (2*m+1)} (ha : a≠0) (hb : b≠0)
    (h : colourIndex m a ha=colourIndex m b hb) : a=b := by
  apply ZMod.val_injective
  have he := congrArg Fin.val h
  change a.val-1=b.val-1 at he
  have hna : a.val≠0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
  have hnb : b.val≠0 := fun h => hb ((ZMod.val_eq_zero b).1 h)
  omega

/-- General reusable transport: a graph injected into an even complete
graph minus one round is colourable by all other rounds. -/
theorem colourable_of_roundRobin_zero_avoiding {V : Type*} (G : SimpleGraph V)
    (e : V ↪ Carrier m)
    (havoid : ∀ v w, G.Adj v w → zeroPartner m (e v)≠e w) :
    HasKColouring G (2*m) := by
  have hn {v w : V} (h : G.Adj v w) : roundColour m (e v) (e w)≠0 :=
    fun hz => havoid v w h (zeroPartner_of_zero_colour m _ _ (fun he => h.ne (e.injective he)) hz)
  refine ⟨{
    colour := fun {v w} h => colourIndex m (roundColour m (e v) (e w)) (hn h)
    symmetric := ?_
    proper := ?_ }⟩
  · intro v w h
    apply Fin.ext
    change (roundColour m (e v) (e w)).val-1=(roundColour m (e w) (e v)).val-1
    rw [roundColour_symm]
  · intro v w z hvw hvz hwz he
    have hc := colourIndex_injective m (hn hvw) (hn hvz) he
    exact hwz (e.injective (roundColour_row_injective m _ _ _
      (fun h => hvw.ne (e.injective h)) (fun h => hvz.ne (e.injective h)) hc))

end
end Main7A2.Collab.PaperLibRoundRobin
#print axioms Main7A2.Collab.PaperLibRoundRobin.colourable_of_roundRobin_zero_avoiding
