import Main7A2.Lean2CubicPrivacyAdaptersLight

/-! Lightweight recovery of the tight-cubic clean population proof
and a single R1 argument eliminating every tight cubic in a bad
density graph with no degree-two vertices. -/
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
open Main7A2.Lean1R1Physical (owners receipt clean)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- LMZ Claim 3.1: the five-neighbour of a tight cubic has four
full neighbours, and each of their other neighbours except the
cubic must be full. -/
theorem tight_cubic_five_remote (hc : SixCritical G) {a b q z : V}
    (ha : G.degree a=3) (hb : G.degree b=5) (e : G.Adj a b)
    (ebq : G.Adj b q) (hq : G.degree q=6) (eqz : G.Adj q z)
    (hza : z≠a) (hzb : z≠b) : G.degree z=6 := by
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  have haq : a≠q := by intro h; rw [h,hq] at ha; omega
  exact tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable e
    (by omega) (by omega) haq hza.symm hzb.symm ebq eqz.symm φ

theorem tight_cubic_five_unique (hc : SixCritical G) {a b c : V}
    (ha : G.degree a=3) (hb : G.degree b=5) (e : G.Adj b a)
    (f : G.Adj b c) (hd : G.degree c≤4) : c=a := by
  classical
  by_contra hn
  let N := (G.neighborFinset b).filter (fun v => G.degree v=6 ∧ v≠a)
  have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  change 7≤G.degree a+N.card at h
  have hs : N⊆((G.neighborFinset b).erase a).erase c := by
    intro v hv
    obtain ⟨hvN,hv6,hva⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨by intro he; rw [he] at hv6; omega,mem_erase.mpr ⟨hva,hvN⟩⟩
  have hh := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨hn,(G.mem_neighborFinset b c).2 f⟩),
    card_erase_of_mem ((G.mem_neighborFinset b a).2 e),G.card_neighborFinset_eq_degree,hb] at hh
  omega

def TightCubicCleanRow (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : Finset V :=
  (clean G).filter (fun q => ∃ b, G.degree b=5 ∧ G.Adj a b ∧ G.Adj b q)

theorem tight_cubic_clean_row (hc : SixCritical G) {a : V} (ha : a∈tightCubics G) :
    2≤(TightCubicCleanRow G a).card := by
  classical
  obtain ⟨ha3,hrow⟩ := mem_filter.mp ha
  have ha3' := (mem_layer G a 3).1 ha3
  let T := (G.neighborFinset a).filter (fun q => G.degree q=6)
  change T.card=2 at hrow
  have hN : (G.neighborFinset a).card=3 := by rw [G.card_neighborFinset_eq_degree,ha3']
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card<(G.neighborFinset a).card by omega)
  have e := (G.mem_neighborFinset a b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hb5 : G.degree b=5 := by
    have h := (edge_minimal hc).adj_degree_sum_ge e
    have h' := hc.degree_le_six b
    omega
  let B := (G.neighborFinset b).filter (fun q => G.degree q=6 ∧ q≠a)
  have hB : 4≤B.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six e.symm
    change 7≤G.degree a+B.card at h
    omega
  have hs : B \ T ⊆ TightCubicCleanRow G a := by
    intro q hq
    obtain ⟨hqB,hqT⟩ := mem_sdiff.mp hq
    obtain ⟨hqN,hq6,_⟩ := mem_filter.mp hqB
    have ebq := (G.mem_neighborFinset b q).1 hqN
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_layer G q 6).2 hq6,?_⟩,⟨b,hb5,e,ebq⟩⟩
    intro z eqz
    by_cases hzb : z=b
    · rw [hzb,hb5]
    · have hza : z≠a := by
        intro he
        subst z
        exact hqT (mem_filter.mpr ⟨(G.mem_neighborFinset a q).2 eqz.symm,hq6⟩)
      rw [tight_cubic_five_remote hc ha3' hb5 e ebq hq6 eqz hza hzb]
      decide
  have hle := card_le_card hs
  have hsplit := card_sdiff_add_card_inter B T
  have hI := card_le_card (inter_subset_right : B∩T⊆T)
  omega

theorem tight_cubic_clean_disjoint (hc : SixCritical G) :
    (↑(tightCubics G) : Set V).PairwiseDisjoint (TightCubicCleanRow G) := by
  intro a ha c hc' hne
  apply disjoint_left.mpr
  intro q hqa hqc
  have ha3 := (mem_layer G a 3).1 (mem_filter.mp ha).1
  have hc3 := (mem_layer G c 3).1 (mem_filter.mp hc').1
  obtain ⟨hqC,b,hb5,eab,ebq⟩ := mem_filter.mp hqa
  obtain ⟨_,d,hd5,ecd,edq⟩ := mem_filter.mp hqc
  have hq6 := (mem_layer G q 6).1 (mem_filter.mp hqC).1
  have hdb : d=b := by
    by_contra h
    have hda : d≠a := by intro he; rw [he,ha3] at hd5; omega
    have h' := tight_cubic_five_remote hc ha3 hb5 eab ebq hq6 edq.symm hda h
    omega
  exact hne ((tight_cubic_five_unique hc ha3 hb5 eab.symm (hdb ▸ ecd.symm) (by omega)).symm)

theorem tight_cubic_clean_population (hc : SixCritical G) :
    2*(tightCubics G).card≤(clean G).card := by
  classical
  have hs : (tightCubics G).biUnion (TightCubicCleanRow G)⊆clean G := by
    intro q hq
    obtain ⟨a,_,hq⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hq).1
  have h := card_le_card hs
  rw [card_biUnion (tight_cubic_clean_disjoint hc)] at h
  have h' : (∑ a ∈ tightCubics G, (2:ℕ)) ≤ ∑ a ∈ tightCubics G, (TightCubicCleanRow G a).card :=
    sum_le_sum (fun a ha => tight_cubic_clean_row hc ha)
  calc
    2*(tightCubics G).card = ∑ _a ∈ tightCubics G, (2:ℕ) := by simp [mul_comm]
    _ ≤ _ := h'
    _ ≤ _ := h


theorem tight_cubic_receipt_twelve (hc : SixCritical G) {a : V}
    (ha : G.degree a=3) (hrow : (fullRow G a).card=2) : 12≤receipt G a := by
  classical
  have he : (∑ q∈fullRow G a,6/(owners G q).card)=∑ _q∈fullRow G a,(6:Nat) := by
    apply sum_congr rfl
    intro q hq
    have e := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
    have hq6 := (mem_filter.mp hq).2
    have h := owner_card_one (Or.inl ha) e
      (fun z ez hz => cubic_two_full_private hc ha hrow e.symm hq6 ez hz)
    simp [h]
  change 12≤∑ q∈fullRow G a,6/(owners G q).card
  rw [he]
  simp [hrow]

theorem bad_density_no_tight_cubic (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (tightCubics G).card=0 := by
  classical
  let D := layer G 3
  let T := tightCubics G
  let A := layer G 4
  let Q := layer G 6
  let L := D\T
  have hT : T⊆D := filter_subset _ _
  have hpart := card_sdiff_add_card_eq_card hT
  change L.card+T.card=D.card at hpart
  have hdis : Disjoint L T := by
    apply disjoint_left.mpr
    intro v hv ht
    exact (mem_sdiff.mp hv).2 ht
  have hcover : L∪T=D := sdiff_union_of_subset hT
  have htR (a : V) (ha : a∈T) : 12≤receipt G a :=
    tight_cubic_receipt_twelve hc ((mem_layer G a 3).1 (mem_filter.mp ha).1)
      (mem_filter.mp ha).2
  have hlR (a : V) (ha : a∈L) : 15≤receipt G a := by
    have hd := (mem_layer G a 3).1 (mem_sdiff.mp ha).1
    rcases cubic_full_row_dichotomy hc hd with h|h
    · exact False.elim ((mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩))
    · exact loose_cubic_receipt_bound hc hd h
  have htSum : 12*T.card≤∑ a∈T,receipt G a := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=T) htR
  have hlSum : 15*L.card≤∑ a∈L,receipt G a := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=L) hlR
  have haSum : 9*A.card≤∑ a∈A,receipt G a := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=A)
      (fun a ha => quartic_receipt_bound hc ((mem_layer G a 4).1 ha))
  have hmin (v : V) : 3≤G.degree v := by
    have hm := min_degree_two hc v
    by_contra hn
    have hd : G.degree v=2 := by omega
    have hp := card_pos.mpr ⟨v,(mem_layer G v 2).2 hd⟩
    omega
  have hcons := Main7A2.Lean1R1Physical.clean_adjusted_conservation G hmin
  change (∑ a∈D,receipt G a)+(∑ a∈A,receipt G a)≤6*(Q.card-(clean G).card) at hcons
  rw [←hcover,sum_union hdis] at hcons
  have hclean := tight_cubic_clean_population hc
  change 2*T.card≤(clean G).card at hclean
  have hC : (clean G).card≤Q.card := card_le_card (filter_subset _ _)
  have he := excess_layers hc
  change 2*edgeCount G-5*vertexCount (V:=V)=(Q.card:ℤ)-3*(layer G 2).card-2*D.card-A.card at he
  have hbound : 4*T.card+L.card+A.card≤4 := by omega
  by_contra hn
  change T.card≠0 at hn
  have ht1 : T.card=1 := by omega
  have hD1 : D.card=1 := by omega
  have hQ4 : Q.card≤4 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<T.card by omega)
  have da := (mem_layer G a 3).1 (mem_filter.mp ha).1
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(fullRow G a).card by
    have h := (mem_filter.mp ha).2
    change (fullRow G a).card=2 at h
    omega)
  have dq := (mem_filter.mp hq).2
  have e := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
  have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e.symm
  have hs : (G.neighborFinset q).filter (fun w => G.degree w=6 ∧ w≠a)⊆Q.erase q := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset q w).1 (mem_filter.mp hw).1).ne.symm,
      (mem_layer G w 6).2 (mem_filter.mp hw).2.1⟩
  have h := card_le_card hs
  rw [card_erase_of_mem (show q∈Q from (mem_layer G q 6).2 dq)] at h
  change (layer G 6).card≤4 at hQ4
  omega

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.tight_cubic_clean_population
#print axioms Main7A2.Lean2Equality.Physical.tight_cubic_receipt_twelve
#print axioms Main7A2.Lean2Equality.Physical.bad_density_no_tight_cubic
