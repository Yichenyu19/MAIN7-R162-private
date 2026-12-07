import Main7A2.AuditR79R66PrivateTerminal
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

theorem missing_card_eq (S : DoubleStarTable G x y s) (v : W) :
    (S.col.retainedMissing univ v).card = (T.col.retainedMissing univ v).card := by
  have h := T.col.degree_retained_add_missing univ v
  have h' := S.col.degree_retained_add_missing univ v
  classical
  have hT : (T.col.retainedGraph univ).degree v = (doubleStarCore G x y).degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,T.col.retainedGraph_univ]
  have hS : (S.col.retainedGraph univ).degree v = (doubleStarCore G x y).degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,S.col.retainedGraph_univ]
  rw [hT] at h
  rw [hS] at h'
  omega

/-- An extra missing colour outside a,z persists as an existence
statement when the x-label and the z-vacancy are protected. -/
theorem extra_missing_persists {S : DoubleStarTable G x y s} {z e : Fin 7}
    (hst : T.Stable z S) {p : W} (ep : G.Adj x p) (hps : p ≠ s)
    (hea : e ≠ T.a p) (hez : e ≠ z) (hem : T.col.Missing p e) :
    ∃ d, d ≠ S.a p ∧ d ≠ z ∧ S.col.Missing p d := by
  classical
  by_contra hn
  let A := T.col.retainedMissing univ p
  let B := S.col.retainedMissing univ p
  have hcard : A.card = B.card := (T.missing_card_eq S p).symm
  have hpa := hst.1 p ep hps
  have hsub : B ⊆ ({T.a p,z}:Finset (Fin 7)) := by
    intro c hc
    by_contra h
    have hne : c ≠ T.a p ∧ c ≠ z := by simpa using h
    exact hn ⟨c,fun he => hne.1 (he.trans hpa),hne.2,(mem_filter.mp hc).2⟩
  have hsub' : B ⊆ A := by
    intro c hc
    rcases mem_insert.mp (hsub hc) with h | h
    · rw [h]; exact mem_filter.mpr ⟨mem_univ _,T.a_missing p ep hps⟩
    · rw [mem_singleton.mp h] at hc ⊢
      exact mem_filter.mpr ⟨mem_univ _,(hst.2.2 p).1 (mem_filter.mp hc).2⟩
  have hEq := eq_of_subset_of_card_le hsub' (by omega)
  have heB : e ∈ B := by rw [hEq]; exact mem_filter.mpr ⟨mem_univ _,hem⟩
  have he' := hsub heB
  simp [hea,hez] at he'

/-- R66 private L-row rigidity, including actual preparation of
a root colour different from its label and a vacant M-position.
Every additional vacancy is the single Z-colour. -/
theorem private_L_extra_only_z (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (haz : T.a p ≠ z) {e : Fin 7} (hea : e ≠ T.a p)
    (hem : T.col.Missing p e) : e = z := by
  classical
  by_contra hez
  obtain ⟨R,hr,hR,hrho,_⟩ := T.rho_away hc ex ey hind h (a := T.a p)
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < R.M.card by rw [R.M_card hR]; decide)
  obtain ⟨S,hs,hS,hmV⟩ := R.free_active hc ex ey hind hR (mem_union_right _ hm)
  have hst := hr.trans hs.1
  have hSa := hst.1 p ep hps
  have haS : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,hSa ▸ haz,
    by rw [hSa,hs.2.1]; exact hrho.symm⟩
  have hmS : m ∈ S.M := by rw [hs.M_eq]; exact hm
  obtain ⟨d,hda,hdz,hdm⟩ := T.extra_missing_persists hst ep hps hea hez hem
  by_cases hdU : d ∈ S.U
  · by_cases hdr : d = S.b s
    · exact S.private_rho_terminal hc ex ey hind hS ep hps hp haS (hdr ▸ hdm) hmS hmV
    · exact S.private_N_terminal hc ex ey hind hS ep hps hp haS
        (S.mem_N.mpr ⟨hdU,hdz,hdr⟩) hda hdm hmS (.inr hmV)
  · exact S.private_terminal hc ex ey hind ep hps hp
      (hS.miss _ (S.a_mem_U ep hps) (S.mem_N.mp haS).2.1)
      (S.mem_N.mp haS).2.2 hdU hdm

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.private_L_extra_only_z
