import Main7A2.RootedDonorTransport

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Physical double incidence, independent of the arbitrary first leg. -/
def DonorDouble (d x : V) : Prop :=
  ∀ p, G.Adj x p → G.Adj d p

theorem donorDouble_iff_index (d : V) (i : metTerminals G d) :
    (metPairs G d).Double i ↔ DonorDouble G d i.val := by
  constructor
  · intro h p hp
    let A := metPairs G d
    rcases (A.legs i).exhaustive p hp with h' | h'
    · rw [h']
      exact A.sees_first i
    · rw [h']
      exact h
  · intro h
    exact h _ ((metPairs G d).legs i).e₂

/-- Cross rule at any actual parent of a met terminal, using only
the original RootCross contract for this one donor. -/
theorem met_cross_at_root (hc : SevenCritical G) {d x u v a : V}
    (cross : (metPairs G d).RootCross)
    (hx : x ∈ metTerminals G d) (hu : u ∈ metTerminals G d)
    (hv : v ∈ metTerminals G d)
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (ha : G.Adj x a)
    (U : TerminalLegs (FanRoot G x a) u)
    (W : TerminalLegs (FanRoot G x a) v)
    (hU : G.Adj d U.first) (hW : G.Adj d W.first) :
    CrossRule U W := by
  let r : metTerminals G d := ⟨x,hx⟩
  let i : metTerminals G d := ⟨u,hu⟩
  let j : metTerminals G d := ⟨v,hv⟩
  exact (metPairs G d).cross_at_any_root hc cross
    (r := r) (i := i) (j := j)
    (fun e => hux (congrArg Subtype.val e))
    (fun e => hvx (congrArg Subtype.val e))
    (fun e => huv (congrArg Subtype.val e))
    ha U W hU hW

theorem met_kite_at_root (hc : SevenCritical G) {d x u v a : V}
    (kite : (metPairs G d).RootKite)
    (hx : x ∈ metTerminals G d) (hu : u ∈ metTerminals G d)
    (hv : v ∈ metTerminals G d)
    (hdouble : DonorDouble G d x)
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (ha : G.Adj x a)
    (U : TerminalLegs (FanRoot G x a) u)
    (W : TerminalLegs (FanRoot G x a) v)
    (hU : G.Adj d U.first) (hW : G.Adj d W.first) :
    DoubleRootRule U W := by
  let r : metTerminals G d := ⟨x,hx⟩
  let i : metTerminals G d := ⟨u,hu⟩
  let j : metTerminals G d := ⟨v,hv⟩
  exact (metPairs G d).kite_at_any_root hc kite
    (r := r) (i := i) (j := j) ((donorDouble_iff_index G d r).2 hdouble)
    (fun e => hux (congrArg Subtype.val e))
    (fun e => hvx (congrArg Subtype.val e))
    (fun e => huv (congrArg Subtype.val e))
    ha U W hU hW

/-- Every leg of a different degree-two terminal survives a true
root-edge deletion. The first/second labels are preserved. -/
def otherRootLegs (hc : SevenCritical G) {x a u : V}
    (hx : G.degree x = 2) (hu : G.degree u = 2)
    (hux : u ≠ x) (ha : G.Adj x a)
    (L : TerminalLegs G u) : TerminalLegs (FanRoot G x a) u := by
  have hua : u ≠ a := by
    have h7 := degree_two_parent_full hc hx ha.symm
    intro h
    rw [← h,hu] at h7
    omega
  exact ⟨L.first,L.second,fanRoot_adj_of_ne L.e₁ hux hua,
    fanRoot_adj_of_ne L.e₂ hux hua,L.distinct,
    fun w e => L.exhaustive w (fanRoot_adj_iff.mp e).1⟩

/-- A2 opposite-single obstruction. Two physical donors double at i,j
cannot select opposite parents of x. All cross and kite tests are in
one real colouring rooted at i, not in independent optimal tables. -/
theorem opposite_single_donors_impossible (hc : SevenCritical G)
    {d e x i j : V} (hx : G.degree x = 2) (hi : G.degree i = 2)
    (hj : G.degree j = 2) (hxi : x ≠ i) (hxj : x ≠ j) (hij : i ≠ j)
    (L : TerminalLegs G x) (I : TerminalLegs G i) (J : TerminalLegs G j)
    (hdx : G.Adj d L.first) (hex : G.Adj e L.second)
    (hdi : DonorDouble G d i) (hdj : DonorDouble G d j)
    (hei : DonorDouble G e i) (hej : DonorDouble G e j)
    (cd : (metPairs G d).RootCross) (ce : (metPairs G e).RootCross)
    (kd : (metPairs G d).RootKite) : False := by
  let U := otherRootLegs G hc hi hx hxi I.e₁ L
  let W := otherRootLegs G hc hi hj hij.symm I.e₁ J
  have mdx := (mem_metTerminals G d x).2 ⟨hx,L.first,L.e₁,hdx⟩
  have mex := (mem_metTerminals G e x).2 ⟨hx,L.second,L.e₂,hex⟩
  have mdi := (mem_metTerminals G d i).2 ⟨hi,I.first,I.e₁,hdi _ I.e₁⟩
  have mei := (mem_metTerminals G e i).2 ⟨hi,I.first,I.e₁,hei _ I.e₁⟩
  have mdj := (mem_metTerminals G d j).2 ⟨hj,J.first,J.e₁,hdj _ J.e₁⟩
  have mej := (mem_metTerminals G e j).2 ⟨hj,J.first,J.e₁,hej _ J.e₁⟩
  have c₁₁ := met_cross_at_root G hc cd mdi mdx mdj hxi hij.symm hxj
    I.e₁ U W hdx (hdj _ J.e₁)
  have c₁₂ := met_cross_at_root G hc cd mdi mdx mdj hxi hij.symm hxj
    I.e₁ U W.flip hdx (hdj _ J.e₂)
  have c₂₁ := met_cross_at_root G hc ce mei mex mej hxi hij.symm hxj
    I.e₁ U.flip W hex (hej _ J.e₁)
  have c₂₂ := met_cross_at_root G hc ce mei mex mej hxi hij.symm hxj
    I.e₁ U.flip W.flip hex (hej _ J.e₂)
  have k₁ := met_kite_at_root G hc kd mdi mdx mdj hdi hxi hij.symm hxj
    I.e₁ U W hdx (hdj _ J.e₁)
  have k₂ := met_kite_at_root G hc kd mdi mdx mdj hdi hxi hij.symm hxj
    I.e₁ U W.flip hdx (hdj _ J.e₂)
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour I.e₁
  exact no_three_double_pairs U W c₁₁ c₁₂ c₂₁ c₂₂ k₁ k₂ φ

end Main7A2
