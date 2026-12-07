import Main7A2.R46CFourPrivateBound
import Main7A2.AuditR95TripleClosed

open Finset Main7 Main7A2 Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.Lean0R143
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The k=2 (three-low, seven-full) specialization of the R95/R46
original-graph row bounds. It is the exact missing companion to the
existing four-low theorem: the two quartics exhaust the global
quartic class, R95 gives the full-row cap, and R46 gives the
quartic shared-support cap. -/
theorem three_low_full_high_original_bounds (hc : SevenCritical G)
    (hS : defectSum G≤2) (L : Finset V) (x : ↥L)
    (hL : L.card=3) (hx : G.degree (x:V)=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree (a:V)=4)
    (hmin : ∀ v, 4≤G.degree v)
    (hfive : ∀ v, G.degree v=5 → v=(x:V))
    (hquartic : (univ.filter (fun v : V => G.degree v=4)).card≤2)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7) :
    (∀ v, G.degree v≤5 → v∈L) ∧
    (∀ a : ↥L, a≠x → ∀ q∈fullNeighbours G (a:V),
      (lowHits G q).card≤2) ∧
    (∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2) ∧
    (∀ a, G.degree a=4 →
      ((G.neighborFinset a).filter (fun q =>
        ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) := by
  classical
  have hL4sub : L.erase (x:V)⊆univ.filter (fun v : V => G.degree v=4) := by
    intro v hv
    have hvL := (mem_erase.mp hv).2
    let a : ↥L := ⟨v,hvL⟩
    have ha : a≠x := by
      intro he
      exact (mem_erase.mp hv).1 (congrArg Subtype.val he)
    exact mem_filter.mpr ⟨mem_univ _,hfour a ha⟩
  have hEraseCard : (L.erase (x:V)).card=2 := by
    rw [card_erase_of_mem x.property,hL]
    -- The preceding rewrite closes the arithmetic goal.
  have hD4Eq : L.erase (x:V)=univ.filter (fun v : V => G.degree v=4) := by
    apply eq_of_subset_of_card_le hL4sub
    omega
  have hlow : ∀ v, G.degree v≤5 → v∈L := by
    intro v hv
    by_cases h4 : G.degree v=4
    · have hv4 : v∈univ.filter (fun z : V => G.degree z=4) :=
        mem_filter.mpr ⟨mem_univ _,h4⟩
      have hvE : v∈L.erase (x:V) := hD4Eq.symm ▸ hv4
      exact (mem_erase.mp hvE).2
    · have h5 : G.degree v=5 := by
        have hminv := hmin v
        omega
      have he : v=(x:V) := hfive v h5
      exact he ▸ x.property
  have hcapG : ∀ a : ↥L, a≠x → ∀ q∈fullNeighbours G (a:V),
      (lowHits G q).card≤2 := by
    intro a ha q hq
    exact r95_quartic_Q3_closed hc hS (hfour a ha) hq
  have hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2 := by
    intro q hq
    have hEq : (univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)
        = lowHits G q := by
      ext v
      simp [lowHits,and_comm]
    rw [hEq]
    by_cases howner : ∃ a : ↥L, a≠x ∧ G.Adj (a:V) q
    · obtain ⟨a,ha,haq⟩ := howner
      have hqfull : q∈fullNeighbours G (a:V) :=
        (mem_fullNeighbours G (a:V) q).2 ⟨haq,hfull a q haq⟩
      exact r95_quartic_Q3_closed hc hS (hfour a ha) hqfull
    · have hsub : lowHits G q⊆{(x:V)} := by
        intro v hv
        obtain ⟨hvq,hv5⟩ := (mem_lowHits G q v).1 hv
        have hvL := hlow v hv5
        by_cases hvx : v=(x:V)
        · exact mem_singleton.mpr hvx
        · let a : ↥L := ⟨v,hvL⟩
          have ha : a≠x := by
            intro he
            exact hvx (congrArg Subtype.val he)
          exact False.elim (howner ⟨a,ha,hvq.symm⟩)
      exact (card_le_card hsub).trans (by simp)
  have hshare : ∀ a, G.degree a=4 →
      ((G.neighborFinset a).filter (fun q =>
        ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2 := by
    intro a ha4
    have haL := hlow a (by omega)
    let aa : ↥L := ⟨a,haL⟩
    have haa : aa≠x := by
      intro he
      have hv : a=(x:V) := congrArg Subtype.val he
      rw [hv] at ha4
      omega
    have hF : fullNeighbours G a=G.neighborFinset a := by
      ext q
      simp only [mem_fullNeighbours,SimpleGraph.mem_neighborFinset]
      exact ⟨And.left,fun e => ⟨e,hfull aa q e⟩⟩
    have hFcard : (fullNeighbours G a).card=4 := by
      rw [hF,SimpleGraph.card_neighborFinset_eq_degree,ha4]
      -- The preceding rewrite closes the arithmetic goal.
    have hbad := r46c_four_strong_bad_count hc ha4 hFcard
    have hsub : (G.neighborFinset a).filter (fun q =>
        ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q) ⊆
        (fullNeighbours G a).filter (fun q =>
          ∃ z : V, z≠a ∧ G.Adj q z ∧ G.degree z≤4) := by
      intro q hq
      obtain ⟨hqN,b,hb4,hba,ebq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(hF.symm ▸ hqN),b,hba,ebq.symm,by omega⟩
    exact (card_le_card hsub).trans hbad
  exact ⟨hlow,hcapG,hcap,hshare⟩

end Main7A2.Lean0R143
#print axioms Main7A2.Lean0R143.three_low_full_high_original_bounds
