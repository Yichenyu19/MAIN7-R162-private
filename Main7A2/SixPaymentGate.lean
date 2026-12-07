import Main7.FlowCut
import Main7A2.Discharging

open Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signed contribution of a directed crossing edge to the payment
stability identity. Positive flow is payment from the shore to its complement. -/
def cutCredit (flow : V → V → ℤ) (U : Finset V) : ℤ :=
  ∑ v ∈ U, ∑ w ∈ Finset.univ \ U,
    ((if G.Adj v w then (1 : ℤ) else 0) + flow v w)

/-- The unpaid-plus-inward-payment debt of a physical cut.
For an edge, its summand is 0 for an outward payment, 1 for an unpaid edge,
and 2 for an inward payment. -/
def cutDebt (flow : V → V → ℤ) (U : Finset V) : ℤ :=
  ∑ v ∈ U, ∑ w ∈ Finset.univ \ U,
    ((if G.Adj v w then (1 : ℤ) else 0) - flow v w)

/-- Neighbour incidences inside a physical vertex set count each induced
simple edge twice. This is the integer form used by A2's payment gate. -/
theorem sum_neighboursIn_eq_two_induced_edges (U : Finset V) :
    (∑ v ∈ U, Main7.neighboursIn G U v) =
      2 * (((G.induce (↑U : Set V)).edgeFinset.card : ℕ) : ℤ) := by
  classical
  let H := G.induce (↑U : Set V)
  have hv (v : ↥(↑U : Set V)) :
      Main7.neighboursIn G U v = (H.degree v : ℤ) := by
    have hmap :
        (H.neighborFinset v).map (Function.Embedding.subtype (· ∈ (↑U : Set V))) =
          U.filter (G.Adj (v : V)) := by
      ext w
      rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, (H.mem_neighborFinset v q).mp hq⟩
      · rintro ⟨hw, hadj⟩
        exact ⟨⟨w, hw⟩, (H.mem_neighborFinset v _).mpr hadj, rfl⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    unfold Main7.neighboursIn
    rw [← Finset.sum_filter]
    simp [hcard]
  rw [← Finset.sum_attach U (fun v ↦ Main7.neighboursIn G U v)]
  have hattach : U.attach = (univ : Finset ↥(↑U : Set V)) := by
    ext v
    simp
  rw [hattach]
  simp_rw [hv]
  have hsum : (∑ v, H.degree v) = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  rw [← Nat.cast_sum]
  exact_mod_cast hsum

/-- The degree excess of an induced physical subgraph, expressed by its
actual simple-edge count. -/
theorem inducedExcess_eq_twice_edges_sub (k : ℤ) (U : Finset V) :
    Main7.inducedExcess G k U =
      2 * (((G.induce (↑U : Set V)).edgeFinset.card : ℕ) : ℤ) -
        k * (U.card : ℤ) := by
  have hsum := sum_neighboursIn_eq_two_induced_edges G U
  unfold Main7.inducedExcess
  rw [Finset.sum_sub_distrib, hsum]
  simp [Finset.sum_const, mul_comm]

/-- The physical cut-payment sum is the induced excess plus twice the
number of crossing edges. -/
theorem cutPayment_eq_inducedExcess_add_two_cut (k : ℤ) (U : Finset V) :
    Main7.cutPayment G k U =
      Main7.inducedExcess G k U +
        2 * Main7.edgesBetween G U (Finset.univ \ U) := by
  have hdegree (v : V) :
      (G.degree v : ℤ) =
        Main7.neighboursIn G U v +
          Main7.neighboursIn G (Finset.univ \ U) v := by
    have h := Main7.neighboursIn_sdiff_add G (Finset.subset_univ U) v
    rw [Main7.neighboursIn_univ] at h
    omega
  have hsum :
      (∑ v ∈ U, ((G.degree v : ℤ) - k)) =
        Main7.inducedExcess G k U +
          Main7.edgesBetween G U (Finset.univ \ U) := by
    unfold Main7.inducedExcess Main7.edgesBetween
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hdegree v]
    ring
  unfold Main7.cutPayment
  rw [hsum]
  ring

/-- The crossing credit and debt split twice the physical cut exactly. -/
theorem cutCredit_add_cutDebt_eq_two_edgesBetween
    (flow : V → V → ℤ) (U : Finset V) :
    cutCredit G flow U + cutDebt G flow U =
      2 * Main7.edgesBetween G U (Finset.univ \ U) := by
  unfold cutCredit cutDebt
  calc
    (∑ v ∈ U, ∑ w ∈ Finset.univ \ U,
        ((if G.Adj v w then (1 : ℤ) else 0) + flow v w)) +
      (∑ v ∈ U, ∑ w ∈ Finset.univ \ U,
        ((if G.Adj v w then (1 : ℤ) else 0) - flow v w))
      = ∑ v ∈ U, ∑ w ∈ Finset.univ \ U,
          (((if G.Adj v w then (1 : ℤ) else 0) + flow v w) +
            ((if G.Adj v w then (1 : ℤ) else 0) - flow v w)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_add_distrib]
    _ = 2 * Main7.edgesBetween G U (Finset.univ \ U) := by
      have hterm (v w : V) :
          ((if G.Adj v w then (1 : ℤ) else 0) + flow v w) +
            ((if G.Adj v w then (1 : ℤ) else 0) - flow v w) =
            2 * (if G.Adj v w then (1 : ℤ) else 0) := by ring
      simp_rw [hterm]
      unfold Main7.edgesBetween Main7.neighboursIn
      calc
        (∑ v ∈ U, ∑ w ∈ (Finset.univ \ U),
            2 * (if G.Adj v w then (1 : ℤ) else 0)) =
          ∑ v ∈ U, 2 * (∑ w ∈ (Finset.univ \ U),
            if G.Adj v w then (1 : ℤ) else 0) := by
              apply Finset.sum_congr rfl
              intro v hv
              exact (Finset.mul_sum (Finset.univ \ U)
                (fun w => if G.Adj v w then (1 : ℤ) else 0) 2).symm
        _ = 2 * (∑ v ∈ U, ∑ w ∈ (Finset.univ \ U),
            if G.Adj v w then (1 : ℤ) else 0) := by
              exact (Finset.mul_sum U
                (fun v => ∑ w ∈ (Finset.univ \ U),
                  if G.Adj v w then (1 : ℤ) else 0) 2).symm

/-- Capacity and antisymmetry imply that every unpaid-plus-inward cut
contribution is nonnegative. -/
theorem cutDebt_nonneg (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v)
    (capacity : ∀ v w, -flow v w ≤ (if G.Adj v w then (1 : ℤ) else 0))
    (U : Finset V) :
    0 ≤ cutDebt G flow U := by
  have flow_le_adjacency (v w : V) :
      flow v w ≤ (if G.Adj v w then (1 : ℤ) else 0) := by
    have h := capacity w v
    rw [← anti v w] at h
    simpa [G.adj_comm] using h
  unfold cutDebt
  apply Finset.sum_nonneg
  intro v hv
  apply Finset.sum_nonneg
  intro w hw
  have h := flow_le_adjacency v w
  by_cases hadj : G.Adj v w <;> simp [hadj] at h ⊢ <;> omega

/-- Exact local identity behind A2's six-critical payment gate:
the six-excess of the induced shore is its final charge minus the
unpaid/inward cut debt. -/
theorem inducedExcess_eq_charge_sub_cutDebt
    (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v)
    (U : Finset V) :
    Main7.inducedExcess G 5 U =
      (∑ v ∈ U, Main7.remainingCharge G 5 flow v) -
        cutDebt G flow U := by
  have hflowCut := Main7.cutPayment_eq_charge_and_flow_capacity G 5 flow anti U
  have hcut :
      Main7.cutPayment G 5 U =
        (∑ v ∈ U, Main7.remainingCharge G 5 flow v) + cutCredit G flow U := by
    simpa [cutCredit] using hflowCut
  have hlocal := cutPayment_eq_inducedExcess_add_two_cut G 5 U
  have hsplit := cutCredit_add_cutDebt_eq_two_edgesBetween G flow U
  have hsum :
      Main7.inducedExcess G 5 U + cutCredit G flow U + cutDebt G flow U =
        (∑ v ∈ U, Main7.remainingCharge G 5 flow v) + cutCredit G flow U := by
    calc
      _ = Main7.inducedExcess G 5 U +
          (cutCredit G flow U + cutDebt G flow U) := by ring
      _ = Main7.inducedExcess G 5 U +
          2 * Main7.edgesBetween G U (Finset.univ \ U) := by rw [hsplit]
      _ = Main7.cutPayment G 5 U := hlocal.symm
      _ = _ := hcut
  omega

/-- A2 Appendix: six-payment stability.
The LMZ six-critical density inequality is deliberately an explicit input
(`hLMZ`), not a Lean axiom. The flow hypotheses encode the actual integral
unit-capacity payment system. -/
theorem sixPaymentStability
    (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v)
    (capacity : ∀ v w, -flow v w ≤ (if G.Adj v w then (1 : ℤ) else 0))
    (nonneg : ∀ v, 0 ≤ Main7.remainingCharge G 5 flow v)
    (hExcess : 2 * Main7.edgeCount G - 5 * Main7.vertexCount (V := V) ≤ 3)
    (U : Finset V)
    (Fedges : Finset (Sym2 (↥(↑U : Set V))))
    (hFsub : Fedges ⊆ (G.induce (↑U : Set V)).edgeFinset)
    (hLMZ : 3 ≤ 2 * (Fedges.card : ℤ) - 5 * (U.card : ℤ)) :
    Fedges = (G.induce (↑U : Set V)).edgeFinset ∧
      cutDebt G flow U = 0 ∧
      2 * (Fedges.card : ℤ) - 5 * (U.card : ℤ) = 3 ∧
      (∑ v ∈ U, Main7.remainingCharge G 5 flow v) = 3 := by
  classical
  let H := G.induce (↑U : Set V)
  let extra := H.edgeFinset \ Fedges
  have hcardNat : H.edgeFinset.card = Fedges.card + extra.card := by
    have hle : Fedges.card ≤ H.edgeFinset.card := Finset.card_le_card hFsub
    have hd := Finset.card_sdiff_of_subset hFsub
    dsimp [extra]
    calc
      H.edgeFinset.card =
          (H.edgeFinset.card - Fedges.card) + Fedges.card :=
        (Nat.sub_add_cancel hle).symm
      _ = Fedges.card + (H.edgeFinset \ Fedges).card := by
        rw [hd]
        exact Nat.add_comm _ _
  have hcard : (H.edgeFinset.card : ℤ) =
      (Fedges.card : ℤ) + (extra.card : ℤ) := by
    exact_mod_cast hcardNat
  have hInduced := inducedExcess_eq_twice_edges_sub G 5 U
  have hLocal := inducedExcess_eq_charge_sub_cutDebt G flow anti U
  have hExLocal :
      2 * (H.edgeFinset.card : ℤ) - 5 * (U.card : ℤ) =
        (∑ v ∈ U, Main7.remainingCharge G 5 flow v) -
          cutDebt G flow U := by
    calc
      _ = Main7.inducedExcess G 5 U := hInduced.symm
      _ = _ := hLocal
  have hKappa :
      2 * (Fedges.card : ℤ) - 5 * (U.card : ℤ) =
        (∑ v ∈ U, Main7.remainingCharge G 5 flow v) -
          cutDebt G flow U - 2 * (extra.card : ℤ) := by
    calc
      _ = 2 * (H.edgeFinset.card : ℤ) - 5 * (U.card : ℤ) -
          2 * (extra.card : ℤ) := by rw [hcard]; ring
      _ = _ := by rw [hExLocal]
  have hDebt := cutDebt_nonneg G flow anti capacity U
  have hExtra : 0 ≤ (extra.card : ℤ) := Int.natCast_nonneg _
  have hsumLe :
      (∑ v ∈ U, Main7.remainingCharge G 5 flow v) ≤
        ∑ v : V, Main7.remainingCharge G 5 flow v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    intro v hvUniv hvNot
    exact nonneg v
  have htotal :
      (∑ v : V, Main7.remainingCharge G 5 flow v) =
        2 * Main7.edgeCount G - 5 * Main7.vertexCount (V := V) := by
    simpa [Main7A2.finalCharge, Main7.remainingCharge] using
      Main7A2.totalCharge_eq_edgeExcess G 5 flow anti
  have hsumLe3 :
      (∑ v ∈ U, Main7.remainingCharge G 5 flow v) ≤ 3 := by
    calc
      _ ≤ ∑ v : V, Main7.remainingCharge G 5 flow v := hsumLe
      _ = 2 * Main7.edgeCount G - 5 * Main7.vertexCount (V := V) := htotal
      _ ≤ 3 := hExcess
  have hKappaEq : 2 * (Fedges.card : ℤ) - 5 * (U.card : ℤ) = 3 := by
    rw [hKappa]
    omega
  have hsumEq :
      (∑ v ∈ U, Main7.remainingCharge G 5 flow v) = 3 := by
    rw [hKappa] at hKappaEq
    omega
  have hDebtEq : cutDebt G flow U = 0 := by
    rw [hKappa] at hKappaEq
    omega
  have hExtraEq : (extra.card : ℤ) = 0 := by
    rw [hKappa] at hKappaEq
    omega
  have hExtraNat : extra.card = 0 := by exact_mod_cast hExtraEq
  have hEmpty : extra = ∅ := Finset.card_eq_zero.mp hExtraNat
  have hFedgesEq : Fedges = H.edgeFinset := by
    ext e
    constructor
    · intro he
      exact hFsub he
    · intro he
      by_contra hnot
      have hmem : e ∈ extra := Finset.mem_sdiff.mpr ⟨he, hnot⟩
      rw [hEmpty] at hmem
      simp at hmem
  exact ⟨hFedgesEq, hDebtEq, hKappaEq, hsumEq⟩

/-- If the stability debt vanishes, every crossing edge is paid outwards. -/
theorem crossing_edge_is_outward_payment
    (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v)
    (capacity : ∀ v w, -flow v w ≤ (if G.Adj v w then (1 : ℤ) else 0))
    (U : Finset V) (hDebt : cutDebt G flow U = 0)
    {v w : V} (hv : v ∈ U) (hw : w ∈ Finset.univ \ U) (hadj : G.Adj v w) :
    flow v w = 1 := by
  have flow_le_adjacency (x y : V) :
      flow x y ≤ (if G.Adj x y then (1 : ℤ) else 0) := by
    have h := capacity y x
    rw [← anti x y] at h
    simpa [G.adj_comm] using h
  have hterm (x : V) (hx : x ∈ U) (y : V)
      (hy : y ∈ Finset.univ \ U) :
      0 ≤ (if G.Adj x y then (1 : ℤ) else 0) - flow x y := by
    have h := flow_le_adjacency x y
    by_cases hxy : G.Adj x y <;> simp [hxy] at h ⊢ <;> omega
  have hinner :
      (if G.Adj v w then (1 : ℤ) else 0) - flow v w ≤
        ∑ y ∈ Finset.univ \ U,
          ((if G.Adj v y then (1 : ℤ) else 0) - flow v y) :=
    Finset.single_le_sum (fun y hy ↦ hterm v hv y hy) hw
  have houter :
      (∑ y ∈ Finset.univ \ U,
          ((if G.Adj v y then (1 : ℤ) else 0) - flow v y)) ≤
        cutDebt G flow U := by
    unfold cutDebt
    exact Finset.single_le_sum
      (fun x hx ↦ Finset.sum_nonneg (fun y hy ↦ hterm x hx y hy)) hv
  have hzero :
      (if G.Adj v w then (1 : ℤ) else 0) - flow v w = 0 := by
    have hnonneg := hterm v hv w hw
    have hle := hinner.trans houter
    rw [hDebt] at hle
    omega
  simpa [hadj] using (sub_eq_zero.mp hzero).symm

end Main7A2

