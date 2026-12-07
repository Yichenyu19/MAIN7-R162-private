import Main7A2.R80CThreeTwoSaturation
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem support_owner_unique (hc : SixCritical G) {q a b : V}
    (ha : G.degree a=2) (hb : G.degree b=2)
    (ea : G.Adj a q) (eb : G.Adj b q) : b=a :=
  two_owner_private hc ha ea.symm eb.symm (by omega)

/-- Edges between two-supports only join supports of the same owner. -/
theorem two_support_edge_same_owner (hc : SixCritical G) {a b q w : V}
    (ha : G.degree a=2) (hb : G.degree b=2)
    (ea : G.Adj a q) (eb : G.Adj b w) (e : G.Adj q w) : a=b := by
  by_contra hn
  have hq := two_owner_full hc ha ea
  have hw := two_owner_full hc hb eb
  have haw : a≠w := by intro h; rw [h,hw] at ha; omega
  have hqb : q≠b := by intro h; rw [h,hb] at hq; omega
  have h := two_remote_degree hc ha ea e eb.symm haw hn hqb
  omega

theorem three_two_cover (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=3) (hQ : (degreeClass G 6).card≤10) :
    ∀ v, G.degree v=2 ∨ v∈TwoSupports G ∨ v∈CleanSix G := by
  obtain ⟨h3,h4,h5,_,_⟩ := three_two_degree_profile hc h2 hQ
  obtain ⟨_,_,he,_⟩ := three_two_saturation hc h2 hQ
  intro v
  have hm := min_degree_two hc v
  have hc' := hc.degree_le_six v
  by_cases h : G.degree v=2
  · exact Or.inl h
  have hv6 : G.degree v=6 := by
    by_contra hn
    have hd : G.degree v=3 ∨ G.degree v=4 ∨ G.degree v=5 := by omega
    rcases hd with hd | hd | hd
    · have hp := card_pos.mpr (show (degreeClass G 3).Nonempty from ⟨v,(mem_degreeClass G v 3).2 hd⟩)
      omega
    · have hp := card_pos.mpr (show (degreeClass G 4).Nonempty from ⟨v,(mem_degreeClass G v 4).2 hd⟩)
      omega
    · have hp := card_pos.mpr (show (degreeClass G 5).Nonempty from ⟨v,(mem_degreeClass G v 5).2 hd⟩)
      omega
  have hv := (mem_degreeClass G v 6).2 hv6
  rw [he] at hv
  exact Or.inr (mem_union.mp hv)

end Main7A2.SixDensityLocal
end

namespace Main7A2.ThirteenTable
abbrev Label := Fin 3 ⊕ ((Fin 3 × Fin 2) ⊕ Fin 4)

def allowed : Label → Label → Bool
  | .inl a, .inr (.inl (b,_)) => a == b
  | .inr (.inl (b,_)), .inl a => a == b
  | .inr (.inl (a,i)), .inr (.inl (b,j)) => (a == b) && (i != j)
  | .inr (.inl _), .inr (.inr _) => true
  | .inr (.inr _), .inr (.inl _) => true
  | _, _ => false

def colour : Label → Label → Fin 6
  | .inl a, .inr (.inl (_,i)) => ⟨(2*a.val+4+2*i.val)%6, Nat.mod_lt _ (by decide)⟩
  | .inr (.inl (_,i)), .inl a => ⟨(2*a.val+4+2*i.val)%6, Nat.mod_lt _ (by decide)⟩
  | .inr (.inl (a,_)), .inr (.inl (b,_)) => ⟨(2*min a.val b.val+5)%6, Nat.mod_lt _ (by decide)⟩
  | .inr (.inl (a,i)), .inr (.inr j) => ⟨(2*a.val+i.val+j.val)%6,Nat.mod_lt _ (by decide)⟩
  | .inr (.inr j), .inr (.inl (a,i)) => ⟨(2*a.val+i.val+j.val)%6,Nat.mod_lt _ (by decide)⟩
  | _, _ => 0

theorem colour_symm : ∀ x y : Label, colour x y=colour y x := by decide

def code : Label → Nat
  | .inl a => a.val
  | .inr (.inl (a,i)) => 3+2*a.val+i.val
  | .inr (.inr j) => 9+j.val

theorem code_injective : Function.Injective code := by
  intro x y h
  rcases x with a | (⟨a,i⟩ | j) <;> rcases y with b | (⟨b,k⟩ | l)
  · exact congrArg Sum.inl (Fin.ext h)
  · simp only [code] at h
    have ha := a.isLt
    omega
  · simp only [code] at h
    have ha := a.isLt
    omega
  · simp only [code] at h
    have hb := b.isLt
    omega
  · simp only [code] at h
    have hi := i.isLt
    have hk := k.isLt
    have ha : a=b := Fin.ext (by omega)
    have hik : i=k := Fin.ext (by omega)
    rw [ha,hik]
  · simp only [code] at h
    have ha := a.isLt
    have hi := i.isLt
    omega
  · simp only [code] at h
    have hb := b.isLt
    omega
  · simp only [code] at h
    have hb := b.isLt
    have hk := k.isLt
    omega
  · have he : j=l := Fin.ext (by simp only [code] at h; omega)
    rw [he]

theorem table_code_proper : ∀ x y z : Label, allowed x y=true → allowed x z=true →
    colour x y=colour x z → code y=code z := by decide

theorem table_proper : ∀ x y z : Label, allowed x y=true → allowed x z=true →
    y≠z → colour x y≠colour x z := by
  intro x y z hy hz hne he
  exact hne (code_injective (table_code_proper x y z hy hz he))


theorem colour_of_labels {V : Type*} {G : SimpleGraph V}
    (f : V ↪ Label) (hf : ∀ x y, G.Adj x y → allowed (f x) (f y)=true) :
    HasKColouring G 6 := by
  refine ⟨⟨fun {x y} _ => colour (f x) (f y),?_,?_⟩⟩
  · intro x y e
    exact colour_symm _ _
  · intro x y z e e' hne
    exact table_proper (f x) (f y) (f z) (hf x y e) (hf x z e') (fun h => hne (f.injective h))

end Main7A2.ThirteenTable
#print axioms Main7A2.SixDensityLocal.two_support_edge_same_owner
#print axioms Main7A2.SixDensityLocal.three_two_cover
#print axioms Main7A2.ThirteenTable.table_proper
#print axioms Main7A2.ThirteenTable.colour_of_labels
