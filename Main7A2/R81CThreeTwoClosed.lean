import Main7A2.R81CThirteenTable
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Label the actual three two-owners, their six private supports,
and the four clean full vertices. -/
theorem three_two_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=3) (hQ : (degreeClass G 6).card≤10) : False := by
  classical
  obtain ⟨hC,hU,hEq,hrows⟩ := three_two_saturation hc h2 hQ
  let A := degreeClass G 2
  let S := TwoSupports G
  let C := CleanSix G
  let aidx : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h2)
  let cidx : C ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)
  have ownExists (v : S) : ∃ a, G.degree a=2 ∧ G.Adj a v :=
    two_support_mem.mp v.property
  let own (v : S) : A := ⟨Classical.choose (ownExists v),
    (mem_degreeClass G _ 2).2 (Classical.choose_spec (ownExists v)).1⟩
  have ownEdge (v : S) : G.Adj (own v : V) v :=
    (Classical.choose_spec (ownExists v)).2
  let pidx (a : A) : (G.neighborFinset (a : V)) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe,SimpleGraph.card_neighborFinset_eq_degree]
      exact (mem_degreeClass G a 2).1 a.property)
  let slot (v : S) : Fin 2 := pidx (own v) ⟨v,(G.mem_neighborFinset (own v) v).2 (ownEdge v)⟩
  have hs6 (v : V) (hv : v∈S) : G.degree v=6 := by
    obtain ⟨a,ha,e⟩ := two_support_mem.mp hv
    exact two_owner_full hc ha e
  have hc6 (v : V) (hv : v∈C) : G.degree v=6 :=
    (mem_degreeClass G v 6).1 (mem_filter.mp hv).1
  have haS (v : V) (hv : v∈A) : v∉S := by
    intro h
    have h1 := (mem_degreeClass G v 2).1 hv
    have h2 := hs6 v h
    omega
  have haC (v : V) (hv : v∈A) : v∉C := by
    intro h
    have h1 := (mem_degreeClass G v 2).1 hv
    have h2 := hc6 v h
    omega
  have hsC (v : V) (hv : v∈S) : v∉C :=
    fun h => disjoint_left.mp (two_support_clean_disjoint hc) hv h
  have hcover (v : V) : v∈A ∨ v∈S ∨ v∈C := by
    rcases three_two_cover hc h2 hQ v with h | h
    · exact Or.inl ((mem_degreeClass G v 2).2 h)
    · exact Or.inr h
  let lab (v : V) : ThirteenTable.Label :=
    if ha : v∈A then .inl (aidx ⟨v,ha⟩)
    else if hs : v∈S then .inr (.inl (aidx (own ⟨v,hs⟩),slot ⟨v,hs⟩))
    else .inr (.inr (cidx ⟨v,((hcover v).resolve_left ha).resolve_left hs⟩))
  have labA {v : V} (hv : v∈A) : lab v = .inl (aidx ⟨v,hv⟩) := by
    simp [lab,hv]
  have labS {v : V} (hv : v∈S) :
      lab v = .inr (.inl (aidx (own ⟨v,hv⟩),slot ⟨v,hv⟩)) := by
    have hn : v∉A := fun h => haS v h hv
    simp [lab,hn,hv]
  have labC {v : V} (hv : v∈C) : lab v = .inr (.inr (cidx ⟨v,hv⟩)) := by
    have hn : v∉A := fun h => haC v h hv
    have hs : v∉S := fun h => hsC v h hv
    simp [lab,hn,hs]
  have suppinj {v w : S} (h : (aidx (own v),slot v)=(aidx (own w),slot w)) : v=w := by
    have ho : own v=own w := aidx.injective (congrArg Prod.fst h)
    have hh := congrArg Prod.snd h
    change pidx (own v) ⟨v,(G.mem_neighborFinset (own v) v).2 (ownEdge v)⟩ =
      pidx (own w) ⟨w,(G.mem_neighborFinset (own w) w).2 (ownEdge w)⟩ at hh
    have hp (a b : A) (x : G.neighborFinset (a : V)) (y : G.neighborFinset (b : V))
        (he : a=b) (he' : pidx a x=pidx b y) : (x : V)=(y : V) := by
      subst b
      exact congrArg Subtype.val ((pidx a).injective he')
    exact Subtype.ext (hp _ _ _ _ ho hh)
  have hinj : Function.Injective lab := by
    intro v w he
    rcases hcover v with hv | hv | hv <;> rcases hcover w with hw | hw | hw
    · rw [labA hv,labA hw] at he
      exact congrArg Subtype.val (aidx.injective (Sum.inl.inj he))
    · rw [labA hv,labS hw] at he
      cases he
    · rw [labA hv,labC hw] at he
      cases he
    · rw [labS hv,labA hw] at he
      cases he
    · rw [labS hv,labS hw] at he
      exact congrArg Subtype.val (suppinj (Sum.inl.inj (Sum.inr.inj he)))
    · rw [labS hv,labC hw] at he
      cases (Sum.inr.inj he)
    · rw [labC hv,labA hw] at he
      cases he
    · rw [labC hv,labS hw] at he
      cases (Sum.inr.inj he)
    · rw [labC hv,labC hw] at he
      exact congrArg Subtype.val (cidx.injective (Sum.inr.inj (Sum.inr.inj he)))
  have hAS {a q : V} (ha : a∈A) (hq : q∈S) (e : G.Adj a q) :
      own ⟨q,hq⟩=⟨a,ha⟩ := by
    apply Subtype.ext
    exact support_owner_unique hc ((mem_degreeClass G a 2).1 ha)
      ((mem_degreeClass G (own ⟨q,hq⟩) 2).1 (own ⟨q,hq⟩).property) e (ownEdge ⟨q,hq⟩)
  have hedges (v w : V) (e : G.Adj v w) : ThirteenTable.allowed (lab v) (lab w)=true := by
    rcases hcover v with hv | hv | hv <;> rcases hcover w with hw | hw | hw
    · have h := two_owner_full hc ((mem_degreeClass G v 2).1 hv) e
      have h' := (mem_degreeClass G w 2).1 hw
      omega
    · rw [labA hv,labS hw,hAS hv hw e]
      simp [ThirteenTable.allowed]
    · have hs : w∈S := two_support_mem.mpr ⟨v,(mem_degreeClass G v 2).1 hv,e⟩
      exact False.elim (hsC w hs hw)
    · rw [labS hv,labA hw,hAS hw hv e.symm]
      simp [ThirteenTable.allowed]
    · have ha : own ⟨v,hv⟩=own ⟨w,hw⟩ := by
        apply Subtype.ext
        exact two_support_edge_same_owner hc
          ((mem_degreeClass G (own ⟨v,hv⟩) 2).1 (own ⟨v,hv⟩).property)
          ((mem_degreeClass G (own ⟨w,hw⟩) 2).1 (own ⟨w,hw⟩).property)
          (ownEdge ⟨v,hv⟩) (ownEdge ⟨w,hw⟩) e
      have hn : slot ⟨v,hv⟩≠slot ⟨w,hw⟩ := by
        intro h
        exact e.ne (congrArg Subtype.val (suppinj (Prod.ext (congrArg aidx ha) h)))
      rw [labS hv,labS hw]
      simp [ThirteenTable.allowed,ha,hn]
    · rw [labS hv,labC hw]
      rfl
    · have hs : v∈S := two_support_mem.mpr ⟨w,(mem_degreeClass G w 2).1 hw,e.symm⟩
      exact False.elim (hsC v hs hv)
    · rw [labC hv,labS hw]
      rfl
    · have hm := (G.mem_neighborFinset v w).2 e
      rw [hrows v hv] at hm
      exact False.elim (hsC w hm hw)
  exact hc.no_six_colour (ThirteenTable.colour_of_labels ⟨lab,hinj⟩ hedges)

theorem two_population_final (hc : SixCritical G) (hQ : (degreeClass G 6).card≤10) :
    (degreeClass G 2).card≤2 := by
  have h := two_population_bounded hc hQ
  by_contra hn
  exact three_two_impossible hc (by omega) hQ

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.three_two_impossible
#print axioms Main7A2.SixDensityLocal.two_population_final
