import Main7A2.TightPureBExclusive
open Main7 Finset
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- The sole remaining pure-domain special-centre contract:
no clean full vertex has two distinct C neighbours. -/
def PureCleanCExclusive (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ w a b : V, G.degree w = 7 → (lowHits G w).card = 0 →
    G.Adj w a → G.Adj w b → a ∈ clmzC G → b ∈ clmzC G → a = b

theorem pure_exclusive_of_C_exclusive (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanCExclusive G) : PureCleanExclusive G := by
  classical
  intro w hw hL
  by_cases hB : ((clmzB G).filter (G.Adj w)).Nonempty
  · obtain ⟨y,hy⟩ := hB
    obtain ⟨hyB,ewy⟩ := mem_filter.mp hy
    exact le_of_eq (pure_B_exclusive hc hd hw hL ewy.symm hyB)
  · have hB0 : (clmzB G).filter (G.Adj w) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hB
    have hP : parentSet G = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨t,ht,_⟩ := (mem_parentSet G a).1 ha
      rcases hd t with h | h | h <;> omega
    have hA : allParentHits G w = ∅ := by rw [allParentHits_eq_filter,hP]; simp
    have hC : ((clmzC G).filter (G.Adj w)).card ≤ 1 := by
      by_contra hn
      obtain ⟨a,ha⟩ := Finset.card_pos.mp
        (show 0 < ((clmzC G).filter (G.Adj w)).card by omega)
      obtain ⟨b,hb,hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({a} : Finset V).card < ((clmzC G).filter (G.Adj w)).card by simp; omega)
      obtain ⟨haC,ewa⟩ := mem_filter.mp ha
      obtain ⟨hbC,ewb⟩ := mem_filter.mp hb
      have he := hex w a b hw hL ewa ewb haC hbC
      exact hba (by simp [he])
    simpa [specialHits,hA,hB0] using hC

/-- The pure 3/6/7 domain is now reduced to one exact C--C
physical adjacency obstruction. -/
theorem pure_edge_bound_of_C_exclusive (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanCExclusive G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_exclusive hc hd (pure_exclusive_of_C_exclusive hc hd hex)

end Main7A2.AuditSpecial
