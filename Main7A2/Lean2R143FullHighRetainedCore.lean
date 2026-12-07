import Main7A2.Lean2R143FullHighQConnected
import Main7A2.CrossGroupMixedFullHighStrictLightV3

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.Lean2R143
open Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Adding vertices with an edge into a connected induced core preserves
connectivity, with no assumption on edges among the added vertices. -/
theorem connected_induce_of_links (H : SimpleGraph V) (Q R : Finset V)
    (hQ : Q.Nonempty) (hQR : Q⊆R)
    (hconn : (H.induce (↑Q : Set V)).Connected)
    (hlinks : ∀ e∈R, e∉Q → ∃ q∈Q, H.Adj e q) :
    (H.induce (↑R : Set V)).Connected := by
  classical
  let f : (H.induce (↑Q : Set V)) →g (H.induce (↑R : Set V)) :=
    { toFun := fun q => ⟨q.val,hQR q.property⟩
      map_rel' := fun e => e }
  let q0 : ↥Q := ⟨hQ.choose,hQ.choose_spec⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨f q0,?_⟩
  intro v
  by_cases hv : v.val∈Q
  · let q : ↥Q := ⟨v.val,hv⟩
    have hr := (hconn q0 q).map f
    have he : f q=v := Subtype.ext rfl
    exact he ▸ hr
  · obtain ⟨q,hq,e⟩ := hlinks v v.property hv
    let a : ↥Q := ⟨q,hq⟩
    have hr := (hconn q0 a).map f
    have ha : (H.induce (↑R : Set V)).Adj (f a) v := e.symm
    exact hr.trans ha.reachable

/-- In the odd full-high populations all original seven-vertices
have at least four original seven-neighbours: either VAL at a
quartic applies or there are at most three outside neighbours. -/
theorem odd_original_full_degree (hc : SevenCritical G)
    (L W : Finset V) (x : ↥L)
    (hfour : ∀ a : ↥L, a≠x → G.degree (a:V)=4)
    (hWcard : W.card≤2)
    (hcover : L∪(univ.filter (fun v : V => G.degree v=7))∪W=univ) :
    ∀ q∈(univ.filter (fun v : V => G.degree v=7)),
      4≤((univ.filter (fun v : V => G.degree v=7)).filter (G.Adj q)).card := by
  classical
  let Q := univ.filter (fun v : V => G.degree v=7)
  intro q hq
  change q∈Q at hq
  change 4≤(Q.filter (G.Adj q)).card
  by_cases h : ∃ a : ↥L, a≠x ∧ G.Adj q (a:V)
  · obtain ⟨a,ha,e⟩ := h
    have hv := full_shore_val hc e
    change 8≤G.degree (a:V)+(Q.filter (G.Adj q)).card at hv
    rw [hfour a ha] at hv
    omega
  · have hs : G.neighborFinset q ⊆ (Q.filter (G.Adj q)) ∪ insert (x:V) W := by
      intro v hv
      have e := (G.mem_neighborFinset q v).1 hv
      have hc' : v∈L∪Q∪W := by
        change v∈L∪(univ.filter (fun v : V => G.degree v=7))∪W
        rw [hcover]
        exact mem_univ _
      rcases mem_union.mp hc' with hLQ|hW
      · rcases mem_union.mp hLQ with hL|hQ
        · let a : ↥L := ⟨v,hL⟩
          have he : a=x := by
            by_contra hn
            exact h ⟨a,hn,e⟩
          have he' : v=(x:V) := congrArg Subtype.val he
          exact mem_union_right _ (mem_insert.mpr (Or.inl he'))
        · exact mem_union_left _ (mem_filter.mpr ⟨hQ,e⟩)
      · exact mem_union_right _ (mem_insert_of_mem hW)
    have hc1 := card_le_card hs
    have hc2 := card_union_add_card_inter (Q.filter (G.Adj q)) (insert (x:V) W)
    have hc3 : (insert (x:V) W).card≤W.card+1 := card_insert_le _ _
    rw [G.card_neighborFinset_eq_degree,(mem_filter.mp hq).2] at hc1
    omega

/-- A six-vertex in an odd population has a retained original
seven-neighbour, even if it was covered by the matching. -/
theorem odd_six_retained_full_neighbour
    (L W : Finset V)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7)
    (hWdeg : ∀ w∈W, G.degree w=6)
    (hWcard : W.card≤2)
    (hcover : L∪(univ.filter (fun v : V => G.degree v=7))∪W=univ)
    (M : G.Subgraph) (hm : M.IsMatching)
    [DecidableRel (G.deleteEdges M.edgeSet).Adj] :
    ∀ w∈W, ∃ q∈(univ.filter (fun v : V => G.degree v=7)),
      (G.deleteEdges M.edgeSet).Adj w q := by
  classical
  let Q := univ.filter (fun v : V => G.degree v=7)
  intro w hw
  have hs : G.neighborFinset w ⊆ (Q.filter (G.Adj w)) ∪ W := by
    intro v hv
    have e := (G.mem_neighborFinset w v).1 hv
    have hc' : v∈L∪Q∪W := by
      change v∈L∪(univ.filter (fun v : V => G.degree v=7))∪W
      rw [hcover]
      exact mem_univ _
    rcases mem_union.mp hc' with hLQ|hW
    · rcases mem_union.mp hLQ with hL|hQ
      · have h7 := hfull ⟨v,hL⟩ w e.symm
        have h6 := hWdeg w hw
        omega
      · exact mem_union_left _ (mem_filter.mpr ⟨hQ,e⟩)
    · exact mem_union_right _ hW
  have hc1 := card_le_card hs
  have hc2 := card_union_add_card_inter (Q.filter (G.Adj w)) W
  rw [G.card_neighborFinset_eq_degree,hWdeg w hw] at hc1
  have hrow : 4≤(Q.filter (G.Adj w)).card := by omega
  have hloss := retained_row_loss_light hm Q w
  have hpos : 0<(Q.filter ((G.deleteEdges M.edgeSet).Adj w)).card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp hpos
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

/-- Actual connectedness of the retained six-degree core in BOTH
odd full-high populations.  No extra connectedness or degree premise. -/
theorem odd_retained_full_core_connected (hc : SevenCritical G)
    (k : ℕ) (hk : k=2 ∨ k=3) (L W E : Finset V) (x : ↥L)
    (hLcard : L.card=k+1)
    (hx : G.degree (x:V)=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree (a:V)=4)
    (hWdeg : ∀ w∈W, G.degree w=6) (hWcard : W.card≤2)
    (hQcard : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hcover : L∪(univ.filter (fun v : V => G.degree v=7))∪W=univ)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7)
    (hmin : ∀ v, 4≤G.degree v)
    (M : G.Subgraph) (hm : M.IsMatching) (hE : E⊆W)
    (hMV : M.verts=(↑(univ\E) : Set V))
    [DecidableRel (G.deleteEdges M.edgeSet).Adj] :
    ((G.deleteEdges M.edgeSet).induce
      (↑(univ.filter (fun v : V => (G.deleteEdges M.edgeSet).degree v=6)) : Set V)).Connected := by
  classical
  let H := G.deleteEdges M.edgeSet
  let Q := univ.filter (fun v : V => G.degree v=7)
  let R := univ.filter (fun v : V => H.degree v=6)
  have hLdeg (a : V) (ha : a∈L) : G.degree a=4 ∨ G.degree a=5 := by
    let b : ↥L := ⟨a,ha⟩
    by_cases hb : b=x
    · right
      have he : a=(x:V) := congrArg Subtype.val hb
      rw [he]
      exact hx
    · left
      exact hfour b hb
  have hLQ : Disjoint L Q := by
    apply disjoint_left.mpr
    intro a ha hq
    have hd := hLdeg a ha
    have h7 := (mem_filter.mp hq).2
    omega
  have hLcover : (↑L : Set V)⊆M.verts := by
    intro a ha
    rw [hMV]
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro h
    have hd := hLdeg a ha
    have h6 := hWdeg a (hE h)
    omega
  have hfullQ : ∀ a∈L, ∀ q, G.Adj a q → q∈Q := by
    intro a ha q eq
    exact mem_filter.mpr ⟨mem_univ _,hfull ⟨a,ha⟩ q eq⟩
  have hQdeg := odd_original_full_degree hc L W x hfour hWcard hcover
  have hcQ := retained_Q_connected k hk L Q M hm hLcard hQcard hLQ hLcover hfullQ hQdeg
  have hcls (v : V) : H.degree v=6 ↔ G.degree v=7 ∨ v∈E :=
    (retained_classes_light hc hm E (fun z hz => hWdeg z (hE hz)) hMV hmin v).2.2.2
  have hQsub : Q⊆R := by
    intro q hq
    exact mem_filter.mpr ⟨mem_univ _,(hcls q).2 (Or.inl (mem_filter.mp hq).2)⟩
  have hlinks : ∀ e∈R, e∉Q → ∃ q∈Q,H.Adj e q := by
    intro e he hn
    have hd := (hcls e).1 (mem_filter.mp he).2
    have h7 : ¬G.degree e=7 := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have heW := hE (hd.resolve_left h7)
    exact odd_six_retained_full_neighbour L W hfull hWdeg hWcard hcover M hm e heW
  have hQnon : Q.Nonempty := card_pos.mp (show 0<Q.card by change 0<(univ.filter (fun v : V => G.degree v=7)).card; omega)
  exact connected_induce_of_links H Q R hQnon hQsub hcQ hlinks

end Main7A2.Lean2R143
#print axioms Main7A2.Lean2R143.connected_induce_of_links
#print axioms Main7A2.Lean2R143.odd_original_full_degree
#print axioms Main7A2.Lean2R143.odd_six_retained_full_neighbour
#print axioms Main7A2.Lean2R143.odd_retained_full_core_connected

