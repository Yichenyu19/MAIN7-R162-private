import Main7A2.R56CTripleFrequencyRepair
import Main7A2.R56CFullRowCounts

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Full common rows are the actual missing colours after deleting
both stars. The only possible triple frequency is the root vacancy. -/
theorem r56c_saturated_twin_exclusion (hc : SevenCritical G)
    {q x y a b : V} (R : FiveSaturation G q x y a b)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y) (hy5 : G.degree y = 5)
    {Y : Finset V} (hx : G.neighborFinset x = Y) (hy : G.neighborFinset y = Y)
    (hfull : ∀ v ∈ Y, G.degree v = 7)
    (hAll : ∀ r, G.Adj x r → FiveSaturation G r x y a b) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨r,f,g,hβ,h0,h1,h01⟩ := r55c_actual_saturated_pair hc R hAll φ
  let β := φ.colour f
  have ex (i : ↥Y) : G.Adj x (i : V) :=
    (G.mem_neighborFinset x _).1 (hx.symm ▸ i.property)
  have ey (i : ↥Y) : G.Adj y (i : V) :=
    (G.mem_neighborFinset y _).1 (hy.symm ▸ i.property)
  let Q : ↥Y := ⟨q,hx ▸ (G.mem_neighborFinset x q).2 R.edge.symm⟩
  let P := doubleStarCore G x y
  let hP : P ≤ FanRoot G q x := doubleStarCore_le_root x y q
  let ψ := φ.restrict hP
  have ye (i : ↥Y) : (FanRoot G q x).Adj y (i : V) :=
    fanRoot_adj_of_ne (ey i) R.legA.ne.symm hxy.symm
  have xe (i : ↥Y) (hi : (i : V) ≠ q) : (FanRoot G q x).Adj x (i : V) :=
    (fanRoot_adj_of_ne (ex i).symm hi (ex i).ne.symm).symm
  let A (i : ↥Y) : Fin 7 := if h : (i : V) = q then β else φ.colour (xe i h)
  let B (i : ↥Y) : Fin 7 := φ.colour (ye i)
  have aQ : A Q = β := by simp [A,Q]
  have aeq (i : ↥Y) (hi : (i : V) ≠ q) : A i = φ.colour (xe i hi) := by simp [A,hi]
  have hAm (i : ↥Y) : ψ.Missing (i : V) (A i) := by
    intro w e he
    by_cases hi : (i : V) = q
    · have h : A i = β := by simp [A,hi]
      change φ.colour (hP e) = A i at he
      rcases i with ⟨v,hv⟩
      change v = q at hi
      subst v
      exact hβ (hP e) (he.trans h)
    · apply φ.proper (hP e) (xe i hi).symm e.1.2.2
      change φ.colour (hP e) = A i at he
      exact he.trans ((aeq i hi).trans (φ.symmetric (xe i hi)))
  have hBm (i : ↥Y) : ψ.Missing (i : V) (B i) := by
    intro w e he
    apply φ.proper (hP e) (ye i).symm e.2.2
    change φ.colour (hP e) = B i at he
    exact he.trans (φ.symmetric (ye i))
  have hAI (i j : ↥Y) (hi : i ≠ Q) (hj : j ≠ Q) (hij : i ≠ j) : A i ≠ A j := by
    have hi' : (i : V) ≠ q := fun h => hi (Subtype.ext h)
    have hj' : (j : V) ≠ q := fun h => hj (Subtype.ext h)
    rw [aeq i hi',aeq j hj']
    exact φ.proper _ _ (fun h => hij (Subtype.ext h))
  have hBI : Function.Injective B := by
    intro i j he
    by_contra hn
    exact φ.proper (ye i) (ye j) (fun h => hn (Subtype.ext h)) he
  have hAB (i : ↥Y) : A i ≠ B i := by
    intro h
    by_cases hi : (i : V) = q
    · have ha : A i = β := by simp [A,hi]
      have hb : φ.colour (ye i).symm = β :=
        (φ.symmetric (ye i).symm).trans (h.symm.trans ha)
      rcases i with ⟨v,hv⟩
      change v = q at hi
      subst v
      exact hβ (ye ⟨q,hv⟩).symm hb
    · have he : φ.colour (xe i hi) = φ.colour (ye i) := (aeq i hi).symm.trans h
      exact φ.proper (xe i hi).symm (ye i).symm hxy
        ((φ.symmetric (xe i hi).symm).trans (he.trans (φ.symmetric (ye i))))
  let L (i : ↥Y) : Finset (Fin 7) := {A i,B i}
  have hrow (i : ↥Y) : (L i).card = 2 := card_pair (hAB i)
  have hexact (i : ↥Y) (c : Fin 7) : ψ.Missing (i : V) c ↔ c ∈ L i :=
    r56c_full_row_exact hxy (ex i) (ey i) (hfull i i.property) ψ (hAB i) (hAm i) (hBm i) c
  have hmiss (i : ↥Y) (c : Fin 7) : c ∈ L i → ψ.Missing (i : V) c := (hexact i c).2
  have hf (c : Fin 7) := r56c_row_frequency A B Q β aQ hAI hBI c
  have hfreq (c : Fin 7) (hc' : c ≠ β) : (RowOrientation.occurs L c).card ≤ 2 := by
    simpa [L,hc'] using hf c
  have hβ3 : (RowOrientation.occurs L β).card ≤ 3 := by simpa [L] using hf β
  have hQ : β ∈ L Q := by simp [L,aQ]
  have restore (χ : ProperEdgeColouring P 7) (K : ↥Y → Finset (Fin 7))
      (hk : ∀ i, (K i).card = 2)
      (hkm : ∀ (i : ↥Y) c, c ∈ K i → χ.Missing (i : V) c)
      (hkf : ∀ c, (RowOrientation.occurs K c).card ≤ 2) : False :=
    hc.no_seven_colour (r55c_restore_twin_frequency R.edge.symm (fanRoot_adj_iff.mp R.legA).1.symm
      hind hx hy χ K hk hkm hkf)
  by_cases hβ2 : (RowOrientation.occurs L β).card ≤ 2
  · apply restore ψ L hrow hmiss
    intro c
    by_cases h : c = β
    · simpa [h] using hβ2
    · exact hfreq c h
  have hyβ : ¬ φ.Missing y β := by
    intro hm
    have hB (i : ↥Y) : B i ≠ β := fun h => hm (ye i) h
    have hsub : RowOrientation.occurs L β ⊆
        (univ.filter (fun i => A i = β ∧ i ≠ Q)) ∪ {Q} := by
      intro i hi
      have he := (mem_filter.mp hi).2
      simp only [L,mem_insert,mem_singleton] at he
      have ha := he.resolve_right (fun h => hB i h.symm)
      by_cases hiq : i = Q
      · simp [hiq]
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha.symm,hiq⟩)
    have hcard : (univ.filter (fun i => A i = β ∧ i ≠ Q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hn
      exact hAI i j (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2 hn
        ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm)
    have hh := card_le_card hsub
    have hh' := card_union_le (univ.filter (fun i => A i = β ∧ i ≠ Q)) {Q}
    simp only [card_singleton] at hh'
    omega
  obtain ⟨m,hmx,hmy⟩ := r55c_three_common_present_fresh hc R φ f g hβ h0 h1 h01 hyβ hy5
  have hne : β ≠ m := fun h => hmx f h
  have hm (i : ↥Y) : ¬ ψ.Missing (i : V) m := by
    intro h
    have he := (hexact i m).1 h
    simp only [L,mem_insert,mem_singleton] at he
    rcases he with he | he
    · by_cases hi : (i : V) = q
      · exact hne (by simpa [A,hi] using he.symm)
      · exact hmx (xe i hi) ((aeq i hi).symm.trans he.symm)
    · exact hmy (ye i) he.symm
  obtain ⟨χ,K,hk,hkm,hkf⟩ := r56c_repair_triple_frequency ψ L hrow hmiss hne hβ3 hfreq hm Q hQ
  exact restore χ K hk hkm hkf

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r56c_saturated_twin_exclusion
