import Main7A2.Lean0R152ExposedMatchingLight
import Main7A2.Lean0R149ExposedQuarticCapacity
import Main7A2.Lean0R149NineCoreConnected
import Main7A2.Lean0R150TwoQuarticCritical
import Main7A2.Lean0R151MatchingLight

open Finset Main7 Main7A2.Lean2R143 Main7A2.CrossGroupMixed Main7A2.Lean0R151
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R155
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual graph-level terminal from the residual population and original
local row bounds. Bounded density is an explicit existing interface. -/
theorem exposed_host_pair_impossible (density : KernelLight.BoundedDensity.{u})
    (hc : SevenCritical G) (hS : defectSum G=2)
    (a x b c : V)
    (hax : a≠x) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxb : x≠b) (hxc : x≠c)
    (da : G.degree a=4) (dx : G.degree x=5)
    (db : G.degree b=4) (dc : G.degree c=4)
    (hn : Fintype.card V=13) (he : G.edgeFinset.card=40)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=9)
    (hother : ∀ v, v≠a → v≠b → v≠c → v≠x → G.degree v=7)
    (hfull : ∀ v, G.degree v≤5 → ∀ q, G.Adj v q → G.degree q=7)
    (hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2)
    (hbcOverlap : (G.neighborFinset b∩G.neighborFinset c).card≤2)
    (hoverlap : (G.neighborFinset a∩G.neighborFinset x).card≤2) : False := by
  classical
  obtain ⟨M,hm,hMV⟩ := Main7A2.Lean0R152.exposed_quartic_matching hc hn he da
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  have hHG : H≤G := G.deleteEdges_le _
  have hd (v : V) : H.degree v + (if v=a then 0 else 1)=G.degree v := by
    have h := retained_degree_light hm v
    rw [hMV] at h
    by_cases hv : v=a <;> simpa [H,hv] using h
  have ha4 : H.degree a=4 := by have h := hd a; simp at h; omega
  have hx4 : H.degree x=4 := by have h := hd x; simp [hax.symm] at h; omega
  have hb3 : H.degree b=3 := by have h := hd b; simp [hab.symm] at h; omega
  have hc3 : H.degree c=3 := by have h := hd c; simp [hac.symm] at h; omega
  have hp (v : V) : H.degree v=3 ∨ H.degree v=4 ∨ H.degree v=6 := by
    by_cases h1 : v=a
    · subst v; omega
    by_cases h2 : v=b
    · subst v; omega
    by_cases h3 : v=c
    · subst v; omega
    by_cases h4 : v=x
    · subst v; omega
    have h := hd v
    have hg := hother v h1 h2 h3 h4
    simp [h1] at h
    omega
  have hQeq : KernelLight.Q H=univ.filter (fun v : V => G.degree v=7) := by
    ext v
    simp only [KernelLight.Q,mem_filter,mem_univ,true_and]
    have h := hd v
    by_cases hv : v=a
    · subst v; omega
    · simp [hv] at h; omega
  have hQH : (KernelLight.Q H).card=9 := by rw [hQeq,hQ]
  have hlow (v : V) : H.degree v≤4 ↔ G.degree v≤5 := by
    have h := hd v
    have hh := hp v
    split_ifs at h <;> omega
  have hL : (univ.filter (fun v : V => H.degree v≤4))={a,b,c,x} := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hv
      by_contra h
      push Not at h
      have hg := hother v h.1 h.2.1 h.2.2.1 h.2.2.2
      have hh := (hlow v).1 hv
      omega
    · rintro (rfl|rfl|rfl|rfl) <;> omega
  have hfH (v : V) (hv : H.degree v≤4) (q : V) (e : H.Adj v q) :
      q∈KernelLight.Q H := by
    rw [hQeq]
    exact mem_filter.mpr ⟨mem_univ _,hfull v ((hlow v).1 hv) q (hHG e)⟩
  have hcH (q : V) (dq : H.degree q=6) :
      ((univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)).card≤2 := by
    have hq : q∈KernelLight.Q H := mem_filter.mpr ⟨mem_univ _,dq⟩
    rw [hQeq] at hq
    apply le_trans (card_le_card _) (hcap q (mem_filter.mp hq).2)
    intro v hv
    obtain ⟨hv,e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hlow v).1 (mem_filter.mp hv).2⟩,hHG e⟩
  have hbcH : (H.neighborFinset b∩H.neighborFinset c).card≤2 := by
    apply le_trans (card_le_card _) hbcOverlap
    intro v hv
    obtain ⟨hvb,hvc⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).2 (hHG ((H.mem_neighborFinset _ _).1 hvb)),
      (G.mem_neighborFinset _ _).2 (hHG ((H.mem_neighborFinset _ _).1 hvc))⟩
  have h3class (v : V) (hv : H.degree v=3) : v=b ∨ v=c := by
    by_contra hn'
    push Not at hn'
    have hva : v≠a := by intro he; rw [he,ha4] at hv; omega
    have hvx : v≠x := by intro he; rw [he,hx4] at hv; omega
    have hg := hother v hva hn'.1 hn'.2 hvx
    have hh := hd v
    simp [hva] at hh
    omega
  have hpriv (v : V) (hv : H.degree v=3) :
      ∃ q, H.Adj v q ∧ ∀ w, H.degree w=3 → H.Adj q w → w=v := by
    rcases h3class v hv with hvb|hvc
    · subst v
      have hN : (H.neighborFinset b).card=3 := by rw [H.card_neighborFinset_eq_degree,hb3]
      obtain ⟨q,hq,hnq⟩ := exists_mem_notMem_of_card_lt_card
        (show (H.neighborFinset b∩H.neighborFinset c).card < (H.neighborFinset b).card by omega)
      refine ⟨q,(H.mem_neighborFinset _ _).1 hq,?_⟩
      intro w hw e
      rcases h3class w hw with rfl|rfl
      · rfl
      · exact False.elim (hnq (mem_inter.mpr ⟨hq,(H.mem_neighborFinset _ _).2 e.symm⟩))
    · subst v
      have hN : (H.neighborFinset c).card=3 := by rw [H.card_neighborFinset_eq_degree,hc3]
      obtain ⟨q,hq,hnq⟩ := exists_mem_notMem_of_card_lt_card
        (show (H.neighborFinset b∩H.neighborFinset c).card < (H.neighborFinset c).card by omega)
      refine ⟨q,(H.mem_neighborFinset _ _).1 hq,?_⟩
      intro w hw e
      rcases h3class w hw with rfl|rfl
      · exact False.elim (hnq (mem_inter.mpr ⟨(H.mem_neighborFinset _ _).2 e.symm,hq⟩))
      · rfl
  have hCapacity := capacity_from_two_owner_data H a x b c hax hab hac hbc hxb hxc ha4 hx4 hb3 hc3 hp hL hfH hcH hpriv
  have hinternal (q : V) (hq : q∈KernelLight.Q H) :
      4≤((KernelLight.Q H).filter (H.Adj q)).card := by
    let L := (univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)
    let R := (KernelLight.Q H).filter (H.Adj q)
    have dq := (mem_filter.mp hq).2
    have hL2 : L.card≤2 := hcH q dq
    have hdis : Disjoint L R := by
      apply disjoint_left.mpr
      intro v hv hw
      have hh := (mem_filter.mp (mem_filter.mp hv).1).2
      have hh' := (mem_filter.mp (mem_filter.mp hw).1).2
      omega
    have hU : L∪R=H.neighborFinset q := by
      ext v
      simp only [L,R,KernelLight.Q,mem_union,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
      have h := hp v
      constructor
      · exact fun h => h.elim And.right And.right
      · intro e
        rcases h with h|h|h
        · exact Or.inl ⟨by omega,e⟩
        · exact Or.inl ⟨by omega,e⟩
        · exact Or.inr ⟨h,e⟩
    have hsum := card_union_of_disjoint hdis
    rw [hU,H.card_neighborFinset_eq_degree,dq] at hsum
    change 4≤R.card
    omega
  have hconn := Main7A2.Lean0R149.induced_nine_core_connected (H:=H) (KernelLight.Q H) hQH hinternal
  have hstrict (v : V) (hv : v∉KernelLight.Q H) : 5-(H.degree v:ℤ)<neighboursIn H (KernelLight.Q H) v := by
    have hne : H.degree v≠6 := fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h := hp v
    have hl : H.degree v≤4 := by omega
    have hrow : (KernelLight.Q H).filter (H.Adj v)=H.neighborFinset v := by
      ext q
      simp only [mem_filter,SimpleGraph.mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨hfH v hl q e,e⟩⟩
    rw [KernelLight.neighboursIn_card,hrow,H.card_neighborFinset_eq_degree]
    omega
  have hE : M.verts=(↑(univ\{a}:Finset V):Set V) := by
    rw [hMV]
    ext v
    simp
  have hex := retained_excess_light hm ({a}:Finset V) hE
  rw [hS,card_singleton] at hex
  have hex' : inducedExcess H 5 univ≤3 := by
    rw [inducedExcess_univ_eq_twice_edges_sub]
    change 2*edgeCount H-5*vertexCount (V:=V)=2+1 at hex
    omega
  have hmax (v : V) : H.degree v≤6 := by have h := hp v; omega
  have hncol : ¬ HasKColouring H 6 := by
    rintro ⟨φ⟩
    exact hc.no_seven_colour ⟨φ.restoreMatching hm⟩
  obtain hcol|hcrit := KernelLight.bounded_host_colourable_or_critical H density
    (by omega) (by omega) hmax hCapacity hconn hstrict hex'
  · exact hncol hcol
  · have hsix : SixCritical H := by
      obtain ⟨v,hv,w,e⟩ := hcrit.has_nonisolated_full_vertex hmax
      haveI : Nonempty V := ⟨v⟩
      refine ⟨?_,hmax,⟨v,hv⟩,hcrit.uncolourable,fun e => hcrit.colour_delete_edge e⟩
      refine ⟨?_⟩
      intro u z
      have hu : 0<(H.neighborFinset u).card := by
        rw [H.card_neighborFinset_eq_degree]; have h := hp u; omega
      have hz : 0<(H.neighborFinset z).card := by
        rw [H.card_neighborFinset_eq_degree]; have h := hp z; omega
      obtain ⟨u',eu⟩ := card_pos.mp hu
      obtain ⟨z',ez⟩ := card_pos.mp hz
      exact hcrit.reachable_of_edges ((H.mem_neighborFinset _ _).1 eu) ((H.mem_neighborFinset _ _).1 ez)
    have haxH : (H.neighborFinset a∩H.neighborFinset x).card≤2 := by
      apply le_trans (card_le_card _) hoverlap
      intro v hv
      obtain ⟨hva,hvx⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).2 (hHG ((H.mem_neighborFinset _ _).1 hva)),
        (G.mem_neighborFinset _ _).2 (hHG ((H.mem_neighborFinset _ _).1 hvx))⟩
    exact Main7A2.Lean0R150.two_quartic_critical_impossible hsix a x b c ha4 hx4 hb3 hc3 hbc hQH hfH haxH

end Main7A2.Lean0R155
#print axioms Main7A2.Lean0R155.exposed_host_pair_impossible
