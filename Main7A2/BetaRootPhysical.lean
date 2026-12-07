import Main7A2.DegreeTwoClosure
import Main7A2.AuditBetaTightPath

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Construct the beta-root table from true degrees and a true deleted-edge
colouring, with no extra palette hypothesis. Valid for arbitrary k. -/
theorem betaTable_of_root_degrees {k : ℕ} (hG : ¬ HasKColouring G k)
    {x : V} (L : TerminalLegs G x) (hy : G.degree L.first = k)
    (φ : ProperEdgeColouring (FanRoot G x L.first) k) :
    ∃ β : Fin k, ∃ T : AuditBetaPath.BetaTable G x L.first β, T.col = φ := by
  classical
  let e : (FanRoot G x L.first).Adj x L.second :=
    fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩
  let β := φ.colour e
  have hX (q : Fin k) : φ.Missing x q ↔ q ≠ β := by
    constructor
    · intro h he
      exact h e he.symm
    · intro h w f
      have hw := fanRoot_spoke_iff.mp f
      rcases L.exhaustive w hw.1 with he | he
      · exact False.elim (hw.2 he)
      · subst w
        exact Ne.symm h
  have hY (q : Fin k) (hq : φ.Missing L.first q) : q = β := by
    by_contra hn
    exact hG ⟨φ.restoreEdge q ((hX q).2 hn) hq⟩
  have hcount := φ.degree_add_fanMissing L.e₁ L.first
  have hcard : (φ.retainedMissing univ L.first).card = 1 := by
    rw [hy,if_pos (Or.inr rfl : L.first = x ∨ L.first = L.first)] at hcount
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (φ.retainedMissing univ L.first).card by omega)
  have hmq : φ.Missing L.first q := (Finset.mem_filter.mp hq).2
  have hmβ : φ.Missing L.first β := hY q hmq ▸ hmq
  exact ⟨β,⟨φ,hX,fun c => ⟨hY c,fun h => h.symm ▸ hmβ⟩⟩,rfl⟩

/-- The actual four-vertex tight path gives a degree bound on its last
vertex, using the independently verified beta-path lemma. -/
theorem tight_root_path_degree_ge {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y w z : V} (hx : G.degree x = 2) (hy : G.degree y = k)
    (hxy : G.Adj x y) (eyw : G.Adj y w) (ewz : G.Adj w z)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    k ≤ G.degree z + 1 := by
  classical
  let L := legsOfTwo G hx hxy
  obtain ⟨β,T,hT⟩ := betaTable_of_root_degrees hG L hy φ
  have e : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have f : (FanRoot G x y).Adj z w :=
    fanRoot_adj_of_ne ewz.symm hxz.symm hyz.symm
  have hc := T.col.degree_add_fanMissing hxy z
  rw [if_neg (fun h => h.elim hxz.symm hyz.symm)] at hc
  by_contra hn
  have hcard : 2 ≤ (T.col.retainedMissing univ z).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (T.col.retainedMissing univ z).card by omega)
  obtain ⟨q,hq,hneq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset (Fin k)).card < (T.col.retainedMissing univ z).card by simp; omega)
  have hpq : p ≠ q := fun h => hneq (by simp [h])
  exact AuditBetaPath.tight_path_no_two_missing T hG hxy.ne hxw hxz hyz e f hpq
    (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

/-- The NoInterpairEdges hypothesis of the degree-two section is now a
derived fact about every SevenCritical graph, not an imported contract. -/
theorem no_interpair_edges_of_critical (hc : SevenCritical G) : NoInterpairEdges G := by
  intro x z a b hx hz hxz hxa hzb hab
  have ha := degree_two_parent_full hc hx hxa.symm
  have hb := degree_two_parent_full hc hz hzb.symm
  have hxb : x ≠ b := by
    intro he
    rw [← he,hx] at hb
    omega
  have haz : a ≠ z := by
    intro he
    rw [he,hz] at ha
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxa
  have h := tight_root_path_degree_ge hc.no_seven_colour hx ha hxa hab hzb.symm hxb hxz haz φ
  omega

/-- The whole A2 degree-two section with the interpair path contract
discharged by the shared beta-path proof. -/
theorem no_degree_two_of_remaining_contracts (hc : SevenCritical G)
    (charge : V → ℚ) (hpay : ParentReceipts G charge)
    (hnonneg : ∀ v, 0 ≤ charge v) (htotal : ∑ v, charge v ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    ∀ x, G.degree x ≠ 2 :=
  no_degree_two_of_charge G hc (no_interpair_edges_of_critical hc) charge hpay hnonneg htotal cross kite

end Main7A2
