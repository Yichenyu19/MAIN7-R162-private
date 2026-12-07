import Main7A2.PhysicalDonor

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Construct the two physical legs at a degree-two vertex, placing a
prescribed adjacent parent first. -/
noncomputable def legsOfTwo {x p : V} (hx : G.degree x = 2) (hp : G.Adj x p) :
    TerminalLegs G x := by
  classical
  let N := G.neighborFinset x
  have hpm : p ∈ N := (G.mem_neighborFinset x p).mpr hp
  have hN : N.card = 2 := (SimpleGraph.card_neighborFinset_eq_degree G x).trans hx
  have hcard : (N.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hpm, hN]
  let q := Classical.choose (Finset.card_eq_one.mp hcard)
  have hq : N.erase p = {q} := Classical.choose_spec (Finset.card_eq_one.mp hcard)
  have hqm : q ∈ N.erase p := by rw [hq]; simp
  refine {
    first := p
    second := q
    e₁ := hp
    e₂ := (G.mem_neighborFinset x q).mp (Finset.mem_erase.mp hqm).2
    distinct := (Finset.mem_erase.mp hqm).1.symm
    exhaustive := ?_ }
  intro w hw
  by_cases he : w = p
  · exact Or.inl he
  · have hwm : w ∈ N.erase p := Finset.mem_erase.mpr ⟨he,(G.mem_neighborFinset x w).mpr hw⟩
    rw [hq] at hwm
    exact Or.inr (Finset.mem_singleton.mp hwm)

/-- Exactly the physical degree-two terminals for which this donor sees
at least one parent. -/
noncomputable def metTerminals (d : V) : Finset V := by
  classical
  exact univ.filter (fun x => G.degree x = 2 ∧ ∃ p, G.Adj x p ∧ G.Adj d p)

theorem mem_metTerminals (d x : V) :
    x ∈ metTerminals G d ↔ G.degree x = 2 ∧ ∃ p, G.Adj x p ∧ G.Adj d p := by
  classical
  simp [metTerminals]

/-- All parent pairs are obtained from the actual donor neighbourhood;
neither their number nor an injective enumeration is assumed. -/
noncomputable def metPairs (d : V) : DonorPairs G d (metTerminals G d) := by
  classical
  let witness (i : metTerminals G d) : ∃ p, G.Adj i.val p ∧ G.Adj d p :=
    ((mem_metTerminals G d i.val).1 i.property).2
  let p (i : metTerminals G d) := Classical.choose (witness i)
  have hp (i : metTerminals G d) : G.Adj i.val (p i) ∧ G.Adj d (p i) :=
    Classical.choose_spec (witness i)
  let hd (i : metTerminals G d) := ((mem_metTerminals G d i.val).1 i.property).1
  refine {
    terminal := Subtype.val
    injective := Subtype.val_injective
    degree_two := hd
    legs := fun i => legsOfTwo G (hd i) (hp i).1
    sees_first := ?_ }
  intro i
  exact (hp i).2

/-- Physical neighbour set: all actual donor neighbours that are parents
of degree-two vertices. -/
noncomputable def allParentHits (d : V) : Finset V := by
  classical
  exact (G.neighborFinset d).filter (fun p => ∃ x, G.degree x = 2 ∧ G.Adj x p)

theorem metPairs_parentHits_eq (d : V) :
    (metPairs G d).parentHits = allParentHits G d := by
  classical
  ext w
  rw [(metPairs G d).mem_parentHits]
  change (G.Adj d w ∧ ∃ i : metTerminals G d, G.Adj i.val w) ↔ w ∈ allParentHits G d
  simp only [allParentHits, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hw,i,hi⟩
    exact ⟨hw,i.val,((mem_metTerminals G d i.val).1 i.property).1,hi⟩
  · rintro ⟨hw,x,hx,hxp⟩
    have hm : x ∈ metTerminals G d := (mem_metTerminals G d x).2 ⟨hx,w,hxp,hw⟩
    exact ⟨hw,⟨x,hm⟩,hxp⟩

/-- A2 donor capacity in the original physical graph. Only the two exact
external CLMZ contracts remain as inputs; no donor enumeration, incidence
capacity, cardinality bound, or choice of rooted colouring is assumed. -/
theorem all_parent_hits_le_five {d : V} (hc : SevenCritical G)
    (cross : (metPairs G d).RootCross) (kite : (metPairs G d).RootKite) :
    (allParentHits G d).card ≤ 5 ∧
    ((allParentHits G d).card = 5 →
      (metTerminals G d).card = 3 ∧ (metPairs G d).doubleSet.card = 2) := by
  have h := (metPairs G d).physical_five_parent_bound hc cross kite
  rw [metPairs_parentHits_eq] at h
  simpa only [Fintype.card_coe] using h

end Main7A2
