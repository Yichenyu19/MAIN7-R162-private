import Main7A2.R55CSaturatedPairPalette

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- There is a physical second root when every neighbour of the first
owner is another saturated support of the same four owners. -/
theorem r55c_actual_saturated_pair (hc : SevenCritical G)
    {q x y a b : V} (R : FiveSaturation G q x y a b)
    (hAll : ∀ r, G.Adj x r → FiveSaturation G r x y a b)
    (φ : ProperEdgeColouring (FanRoot G q x) 7) :
    ∃ (r : V) (f : (FanRoot G q x).Adj x r)
      (g : (FanRoot G q x).Adj r y),
      φ.Missing q (φ.colour f) ∧
      φ.colour R.legA ∈ commonPresent φ ∧
      φ.colour g ∈ commonPresent φ ∧
      φ.colour R.legA ≠ φ.colour g := by
  classical
  obtain ⟨β,hβ⟩ := R.root_missing φ
  have hq : φ.Missing q β := (mem_filter.mp (show β ∈ φ.retainedMissing univ q by rw [hβ]; simp)).2
  have hx : ¬ φ.Missing x β := fun h => hc.no_seven_colour ⟨φ.restoreEdge β hq h⟩
  obtain ⟨r,f,hf⟩ := φ.exists_colour_of_not_missing hx
  have hrq : r ≠ q := by
    intro h
    subst r
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := x) (b := q))
  let S := hAll r (fanRoot_adj_iff.mp f).1
  have hyx : y ≠ x := (fanRoot_spoke_iff.mp S.legA).2
  let g : (FanRoot G q x).Adj r y :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp S.legA).1 hrq f.ne.symm
  exact ⟨r,f,g,hf.symm ▸ hq,r55c_two_saturated_stems_common hc R S φ f (hf.symm ▸ hq) g⟩

/-- In the triple-frequency case of Appendix C, the repeated root
colour and the two distinct shared-row colours force a fresh colour
missing at both five-owners in the original root table. -/
theorem r55c_three_common_present_fresh (hc : SevenCritical G)
    {q x y a b : V} (R : FiveSaturation G q x y a b)
    (φ : ProperEdgeColouring (FanRoot G q x) 7)
    {r : V} (f : (FanRoot G q x).Adj x r) (g : (FanRoot G q x).Adj r y)
    (hβ : φ.Missing q (φ.colour f))
    (h0 : φ.colour R.legA ∈ commonPresent φ)
    (h1 : φ.colour g ∈ commonPresent φ)
    (h01 : φ.colour R.legA ≠ φ.colour g)
    (hyβ : ¬ φ.Missing y (φ.colour f))
    (hy5 : G.degree y = 5) :
    ∃ m, φ.Missing x m ∧ φ.Missing y m := by
  classical
  let A := φ.retainedMissing univ x
  let B := univ \ φ.retainedMissing univ y
  let T : Finset (Fin 7) := {φ.colour f,φ.colour R.legA,φ.colour g}
  have hyq : y ≠ q := R.legA.ne.symm
  have hyx : y ≠ x := (fanRoot_spoke_iff.mp R.legA).2
  have hA := φ.degree_add_fanMissing R.edge x
  simp only [R.dy,or_true,ite_true] at hA
  have hY := φ.degree_add_fanMissing R.edge y
  simp only [hy5,hyq,hyx,or_self,ite_false,Nat.add_zero] at hY
  have hB : B.card = 5 := by
    unfold B
    have h := card_sdiff_add_card_eq_card (subset_univ (φ.retainedMissing univ y))
    rw [card_univ,Fintype.card_fin] at h
    omega
  have hβ0 : φ.colour f ≠ φ.colour R.legA := fun h => hβ R.legA h.symm
  have hβ1 : φ.colour f ≠ φ.colour g := fun h => (mem_filter.mp h1).2.1 (h ▸ hβ)
  have hT : T.card = 3 := by simp [T,hβ0,hβ1,h01]
  have hxβ : ¬ φ.Missing x (φ.colour f) := fun h => hc.no_seven_colour ⟨φ.restoreEdge _ hβ h⟩
  have h0y : ¬ φ.Missing y (φ.colour R.legA) := fun h => h R.legA.symm (φ.symmetric R.legA.symm)
  have h1y : ¬ φ.Missing y (φ.colour g) := fun h => h g.symm (φ.symmetric g.symm)
  have hTB : T ⊆ B := by
    intro c h
    simp only [T,mem_insert,mem_singleton] at h
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro hc'
    have hm := (mem_filter.mp hc').2
    rcases h with rfl | rfl | rfl
    · exact hyβ hm
    · exact h0y hm
    · exact h1y hm
  have hdis : Disjoint A T := by
    apply disjoint_left.mpr
    intro c h h'
    have hm := (mem_filter.mp h).2
    simp only [T,mem_insert,mem_singleton] at h'
    rcases h' with rfl | rfl | rfl
    · exact hxβ hm
    · exact (mem_filter.mp h0).2.2 hm
    · exact (mem_filter.mp h1).2.2 hm
  by_contra hn
  have hAB : A ⊆ B := by
    intro c h
    exact mem_sdiff.mpr ⟨mem_univ _,fun hy => hn ⟨c,(mem_filter.mp h).2,(mem_filter.mp hy).2⟩⟩
  have hh := card_le_card (union_subset hAB hTB)
  rw [card_union_of_disjoint hdis,hT,hB] at hh
  change 5 + A.card = 8 at hA
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r55c_actual_saturated_pair
#print axioms Main7A2.AuditSpecial.r55c_three_common_present_fresh
