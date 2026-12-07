import Main7A2.CrossGroupMixedQuarticCover

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem incidence_count (A B : Finset V) :
    (∑ a∈A, (B.filter (G.Adj a)).card) =
      ∑ b∈B, (A.filter (G.Adj b)).card := by
  classical
  calc
    _ = ∑ a∈A, ∑ b∈B, if G.Adj a b then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter]
      simp
    _ = ∑ b∈B, ∑ a∈A, if G.Adj a b then (1:ℕ) else 0 := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      rw [← sum_filter]
      simp [G.adj_comm]

/-- In the 4-low / 9-full / 5-six profile, the actual R95/R46
owner-capacity and quartic-overlap bounds force every seven-vertex
to have a quartic owner. Vizing adjacency then gives at least four
full neighbours at every seven-vertex. Double counting all three
shores (low, full, six) yields the exact cross budget 10. -/
theorem five_six_cross_budget
    (hc : SevenCritical G)
    (L W : Finset V) (x : ↥L)
    (hL : L.card=4) (hx : G.degree (x:V)=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree (a:V)=4)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=9)
    (hW : W.card=5) (hWdeg : ∀ w∈W, G.degree w=6)
    (hcover : L ∪ (univ.filter (fun v : V => G.degree v=7)) ∪ W=univ)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7)
    (hcap : ∀ q∈(univ.filter (fun v : V => G.degree v=7)),
      (univ.filter (fun a : ↥L => G.Adj (a:V) q)).card≤2)
    (hbudget : ∀ a : ↥L, a≠x →
      ((G.neighborFinset (a:V))∩((univ.erase x).erase a).biUnion
        (fun b : ↥L => G.neighborFinset (b:V))).card≤2) :
    (∑ w∈W, ((univ.filter (fun v : V => G.degree v=7)).filter (G.Adj w)).card)≤10 := by
  classical
  let Q : Finset V := univ.filter (fun v : V => G.degree v=7)
  let N (a : ↥L) : Finset V := Q.filter (G.Adj (a:V))
  let lowCount (q : V) : ℕ := (L.filter (G.Adj q)).card
  let fullCount (q : V) : ℕ := (Q.filter (G.Adj q)).card
  let sixCount (q : V) : ℕ := (W.filter (G.Adj q)).card

  have hlow (v : V) (hv : v∈L) : G.degree v=4 ∨ G.degree v=5 := by
    let a : ↥L := ⟨v,hv⟩
    by_cases ha : a=x
    · right
      have he : (a:V)=(x:V) := congrArg Subtype.val ha
      have hdeg : G.degree (a:V)=5 := by
        calc
          G.degree (a:V)=G.degree (x:V) := congrArg (fun v : V => G.degree v) he
          _=5 := hx
      simpa [a] using hdeg
    · left
      exact hfour a ha

  have hLQ : Disjoint L Q := by
    apply disjoint_left.mpr
    intro v hvL hvQ
    have h7 := (mem_filter.mp hvQ).2
    rcases hlow v hvL with h4|h5 <;> omega
  have hLW : Disjoint L W := by
    apply disjoint_left.mpr
    intro v hvL hvW
    have h6 := hWdeg v hvW
    rcases hlow v hvL with h4|h5 <;> omega
  have hQW : Disjoint Q W := by
    apply disjoint_left.mpr
    intro v hvQ hvW
    have h7 := (mem_filter.mp hvQ).2
    have h6 := hWdeg v hvW
    omega

  have hrow (a : ↥L) : N a=G.neighborFinset (a:V) := by
    ext q
    simp only [N, Q, mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · exact And.right
    · intro e
      exact ⟨⟨mem_univ q,hfull a q e⟩,e⟩

  have hrest : (∑ a∈L.erase (x:V), G.degree a)=12 := by
    calc
      _ = ∑ a∈L.erase (x:V),(4:ℕ) := by
        apply sum_congr rfl
        intro a ha
        have hne : (⟨a,(mem_erase.mp ha).2⟩ : ↥L)≠x := by
          intro he
          exact (mem_erase.mp ha).1 (congrArg Subtype.val he)
        exact hfour ⟨a,(mem_erase.mp ha).2⟩ hne
      _ = 12 := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem x.property,hL]
        norm_num
  have hsum := sum_erase_add (s:=L) (f:=fun a : V => G.degree a) x.property
  rw [hrest,hx] at hsum
  have hdegreeL : (∑ a∈L,G.degree a)=17 := by omega

  have hrowSum : (∑ a∈L,(Q.filter (G.Adj a)).card)=17 := by
    calc
      _ = ∑ a∈L,G.degree a := by
        apply sum_congr rfl
        intro a ha
        change (N ⟨a,ha⟩).card=G.degree a
        rw [hrow,G.card_neighborFinset_eq_degree]
      _ = 17 := hdegreeL

  have hlowSum : (∑ q∈Q,lowCount q)=17 := by
    calc
      _ = ∑ a∈L,(Q.filter (G.Adj a)).card := incidence_count Q L
      _ = 17 := hrowSum

  have howner : ∀ q∈Q, ∃ a : ↥L, a≠x ∧ G.degree (a:V)=4 ∧ G.Adj (a:V) q := by
    have hWcard : Fintype.card ↥L=4 := by simpa using hL
    have hQcard : Q.card=9 := by simpa [Q] using hQ
    have hNfour : ∀ a : ↥L, a≠x → (N a).card=4 := by
      intro a ha
      rw [hrow,G.card_neighborFinset_eq_degree,hfour a ha]
    have hNsub : ∀ a : ↥L, N a⊆Q := by
      intro a
      exact filter_subset _ _
    have hNcap : ∀ q∈Q, (univ.filter (fun a : ↥L => q∈N a)).card≤2 := by
      intro q hq
      have heq : (univ.filter (fun a : ↥L => q∈N a)) =
          univ.filter (fun a : ↥L => G.Adj (a:V) q) := by
        ext a
        simp [N,Q,hq]
      rw [heq]
      exact hcap q hq
    have hNbudget : ∀ a : ↥L, a≠x →
        (N a∩((univ.erase x).erase a).biUnion N).card≤2 := by
      intro a ha
      simpa [N,hrow] using hbudget a ha
    have hcoverQ := three_quartic_cover Q N x hWcard hQcard
      hNfour hNsub hNcap hNbudget
    intro q hq
    obtain ⟨a,ha,haq⟩ := hcoverQ q hq
    exact ⟨a,ha,hfour a ha,(mem_filter.mp haq).2⟩

  have hfullLower (q : V) (hq : q∈Q) : 4≤fullCount q := by
    obtain ⟨a,ha,hda,haq⟩ := howner q hq
    have hv := full_shore_val hc haq.symm
    have hv' : 8≤4+fullCount q := by
      simpa [Q,fullCount,hda] using hv
    omega

  have hQL (q : V) :
      Disjoint (Q.filter (G.Adj q)) (L.filter (G.Adj q)) := by
    apply disjoint_left.mpr
    intro v hvQ hvL
    exact (disjoint_left.mp hLQ) (mem_filter.mp hvL).1 (mem_filter.mp hvQ).1
  have hQLW (q : V) :
      Disjoint (Q.filter (G.Adj q) ∪ L.filter (G.Adj q)) (W.filter (G.Adj q)) := by
    apply disjoint_left.mpr
    intro v hv hvW
    rcases mem_union.mp hv with hvQ|hvL
    · exact (disjoint_left.mp hQW) (mem_filter.mp hvQ).1 (mem_filter.mp hvW).1
    · exact (disjoint_left.mp hLW) (mem_filter.mp hvL).1 (mem_filter.mp hvW).1

  have hsplit (q : V) :
      G.neighborFinset q =
        (Q.filter (G.Adj q) ∪ L.filter (G.Adj q)) ∪ W.filter (G.Adj q) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset,mem_union,mem_filter]
    constructor
    · intro hv
      have hp : v∈L∪Q∪W := by
        change v∈L∪(univ.filter (fun z : V => G.degree z=7))∪W
        rw [hcover]
        exact mem_univ _
      rcases mem_union.mp hp with hp|hw
      · rcases mem_union.mp hp with hl|hq
        · exact Or.inl (Or.inr ⟨hl,hv⟩)
        · exact Or.inl (Or.inl ⟨hq,hv⟩)
      · exact Or.inr ⟨hw,hv⟩
    · rintro ((⟨_,hv⟩|⟨_,hv⟩)|⟨_,hv⟩)
      · exact hv
      · exact hv
      · exact hv

  have hdegreeSplit (q : V) :
      G.degree q=fullCount q+lowCount q+sixCount q := by
    have hcq := G.card_neighborFinset_eq_degree q
    rw [hsplit q,card_union_of_disjoint (hQLW q),
      card_union_of_disjoint (hQL q)] at hcq
    simpa [fullCount,lowCount,sixCount] using hcq.symm

  have hQcard : Q.card=9 := by simpa [Q] using hQ
  have hfullSum : 36≤(∑ q∈Q,fullCount q) := by
    calc
      36 = 4*Q.card := by rw [hQcard]
      _ = ∑ q∈Q,(4:ℕ) := by simp [mul_comm]
      _ ≤ ∑ q∈Q,fullCount q := by
        apply sum_le_sum
        intro q hq
        exact hfullLower q hq

  have hdegreeQ : (∑ q∈Q,G.degree q)=63 := by
    calc
      _ = ∑ q∈Q,(7:ℕ) := by
        apply sum_congr rfl
        intro q hq
        exact (mem_filter.mp hq).2
      _ = 63 := by simp [hQcard]

  have hsumSplit :
      (∑ q∈Q,G.degree q)=
        (∑ q∈Q,fullCount q)+(∑ q∈Q,lowCount q)+(∑ q∈Q,sixCount q) := by
    calc
      _ = ∑ q∈Q,(fullCount q+lowCount q+sixCount q) := by
        apply sum_congr rfl
        intro q hq
        exact hdegreeSplit q
      _ = _ := by simp [sum_add_distrib,add_assoc]

  have hsixSum : (∑ q∈Q,sixCount q)≤10 := by
    rw [hdegreeQ,hlowSum] at hsumSplit
    omega
  have hdouble : (∑ w∈W,(Q.filter (G.Adj w)).card)=∑ q∈Q,sixCount q := by
    simpa [sixCount] using (incidence_count Q W).symm
  simpa [Q] using hdouble ▸ hsixSum

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.five_six_cross_budget
