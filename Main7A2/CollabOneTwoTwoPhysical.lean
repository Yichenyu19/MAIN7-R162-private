import Main7A2.CollabOneTwoTwoCovered
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem core_five_disjoint :
    Disjoint (activeSix G ∪ CleanSix G) (degreeClass G 5) := by
  apply disjoint_left.mpr
  intro v hv hw
  have h5 := (mem_degreeClass G v 5).1 hw
  rcases mem_union.mp hv with h|h
  · have := (mem_filter.mp (mem_sdiff.mp h).1).2
    omega
  · have := (mem_degreeClass G v 6).1 (mem_filter.mp h).1
    omega

theorem one_two_two_five_all_clean (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=2) {v c : V}
    (hv : v∈degreeClass G 5) (hcC : c∈CleanSix G) : G.Adj v c := by
  classical
  have h := (one_two_five_clean_row hc h2 hQ hbad hv).2
  have hC := (one_two_populations hc h2 hQ hbad).2.1
  rw [r35c_neighboursIn_card] at h
  have he : (CleanSix G).filter (G.Adj v)=CleanSix G :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact (mem_filter.mp (he.symm ▸ hcC)).2

theorem one_two_active_core_degree (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    neighboursIn G (activeSix G ∪ CleanSix G) q=4 := by
  classical
  have h := one_two_active_residual_degree hc h2 hQ hbad hq
  unfold OneTwoResidual at h
  rw [neighboursIn_disjoint_union G core_five_disjoint] at h
  have hz : neighboursIn G (degreeClass G 5) q=0 := by
    rw [r35c_neighboursIn_card]
    have he : (degreeClass G 5).filter (G.Adj q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact one_two_five_avoids_active hc h2 hQ hbad
        ((mem_degreeClass G v 5).1 (mem_filter.mp hv).1) hq (mem_filter.mp hv).2.symm
    rw [he,card_empty]
    norm_num
  omega

theorem one_two_two_clean_core_degree (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=2) {c : V} (hcC : c∈CleanSix G) :
    neighboursIn G (activeSix G ∪ CleanSix G) c=2 := by
  classical
  have h := one_two_clean_residual_degree hc h2 hQ hbad hcC
  unfold OneTwoResidual at h
  rw [neighboursIn_disjoint_union G core_five_disjoint] at h
  have he : (degreeClass G 5).filter (G.Adj c)=degreeClass G 5 := by
    ext v
    constructor
    · exact fun hv => (mem_filter.mp hv).1
    · intro hv
      exact mem_filter.mpr ⟨hv,(one_two_two_five_all_clean hc h2 hQ hbad h5 hv hcC).symm⟩
  have hh : neighboursIn G (degreeClass G 5) c=2 := by
    rw [r35c_neighboursIn_card,he,h5]
    norm_num
  omega

theorem one_two_two_core_labels (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=2) :
    ∃ m∈tables2, ∃ p : (activeSix G ∪ CleanSix G : Finset V) ↪ Fin 16,
      (∀ v : (activeSix G ∪ CleanSix G : Finset V), (v:V)∈activeSix G → (p v).val<3) ∧
      (∀ v : (activeSix G ∪ CleanSix G : Finset V), (v:V)∈CleanSix G → (p v).val ≥ 3 ∧ (p v).val<7) ∧
      (∀ v w : (activeSix G ∪ CleanSix G : Finset V), G.Adj v w → digit m (p v) (p w)≠0) := by
  classical
  let R := activeSix G
  let C := CleanSix G
  let B := R∪C
  obtain ⟨_,hC,hR⟩ := one_two_populations hc h2 hQ hbad
  have hB : B=R∪C := rfl
  have hd : Disjoint R C := disjoint_left.mpr (fun _ hr hc' =>
    (mem_sdiff.mp hr).2 (mem_union_right _ hc'))
  have hcard : B.card=7 := by
    rw [hB,card_union_of_disjoint hd]
    change R.card=3 at hR
    change C.card=4 at hC
    omega
  let er : Fin 3 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hR)).symm
  let ec : Fin 4 ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)).symm
  let dec : Fin 7 → B := fun i =>
    if hi : i.val<3 then ⟨er ⟨i.val,hi⟩,by rw [hB]; exact mem_union_left _ (er ⟨i.val,hi⟩).property⟩
    else ⟨ec ⟨i.val-3,by omega⟩,by rw [hB]; exact mem_union_right _ (ec ⟨i.val-3,by omega⟩).property⟩
  have hr (i : Fin 7) (hi : i.val<3) : (dec i:V)∈R := by
    simp only [dec,dif_pos hi]
    exact (er ⟨i.val,hi⟩).property
  have hc' (i : Fin 7) (hi : ¬i.val<3) : (dec i:V)∈C := by
    simp only [dec,dif_neg hi]
    exact (ec ⟨i.val-3,by omega⟩).property
  have hsurj : Function.Surjective dec := by
    intro v
    have hv : (v:V)∈R∪C := by
      rw [← hB]
      exact v.property
    rcases mem_union.mp hv with hv|hv
    · let i := er.symm ⟨v,hv⟩
      refine ⟨ri i,Subtype.ext ?_⟩
      have hi : (ri i).val<3 := i.isLt
      simp only [dec,dif_pos hi]
      change (er i:V)=v
      simp [i]
    · let j := ec.symm ⟨v,hv⟩
      refine ⟨ci j,Subtype.ext ?_⟩
      have hi : ¬(ci j).val<3 := by simp [ci]
      simp only [dec,dif_neg hi]
      have hj : (⟨(ci j).val-3,by have := j.isLt; simp [ci]⟩:Fin 4)=j := by
        apply Fin.ext
        simp [ci]
      rw [hj]
      change (ec j:V)=v
      simp [j]
  have hbij := (Fintype.bijective_iff_surjective_and_card dec).2
    ⟨hsurj,by rw [Fintype.card_fin,Fintype.card_coe,hcard]⟩
  let e : Fin 7 ≃ B := Equiv.ofBijective dec hbij
  let a : Fin 7 → Fin 7 → Bool := fun i j => decide (G.Adj (e i : V) (e j : V))
  have haS (i j : Fin 7) : a i j=a j i := by
    by_cases h : G.Adj (e i : V) (e j : V)
    · simp [a,h,h.symm]
    · have h' : ¬ G.Adj (e j : V) (e i : V) := fun h' => h h'.symm
      simp [a,h,h']
  have haD (i : Fin 7) : a i i=false := by simp [a]
  have hdeg (i : Fin 3) : countTrue (a (ri i))=4 := by
    change countTrue (fun j => decide (G.Adj (e (ri i) : V) (e j : V)))=4
    rw [indexed_countTrue B e (G.Adj (e (ri i) : V))]
    have h : neighboursIn G B (e (ri i) : V)=4 := by
      exact one_two_active_core_degree hc h2 hQ hbad (hr (ri i) i.isLt)
    rw [r35c_neighboursIn_card] at h
    exact_mod_cast h
  have hclean (j : Fin 4) : countTrue (a (ci j))=2 := by
    change countTrue (fun i => decide (G.Adj (e (ci j) : V) (e i : V)))=2
    rw [indexed_countTrue B e (G.Adj (e (ci j) : V))]
    have h : neighboursIn G B (e (ci j) : V)=2 := by
      exact one_two_two_clean_core_degree hc h2 hQ hbad h5 (hc' (ci j) (by simp [ci]))
    rw [r35c_neighboursIn_card] at h
    exact_mod_cast h
  obtain ⟨m,hm,p,hpR,hpC,hpE⟩ := two_matrix_covered a haS haD hdeg hclean
  refine ⟨m,hm,e.symm.toEmbedding.trans p,?_,?_,?_⟩
  · intro v hv
    have he : (dec (e.symm v):V)=v := congrArg Subtype.val (e.apply_symm_apply v)
    have hi : (e.symm v).val<3 := by
      by_contra hn
      have hh := hc' (e.symm v) hn
      rw [he] at hh
      exact disjoint_left.mp hd hv hh
    exact hpR _ hi
  · intro v hv
    have he : (dec (e.symm v):V)=v := congrArg Subtype.val (e.apply_symm_apply v)
    have hi : (e.symm v).val ≥ 3 := by
      by_contra hn
      have hh := hr (e.symm v) (by omega)
      rw [he] at hh
      exact disjoint_left.mp hd hh hv
    exact hpC _ hi
  · intro v w evw
    apply hpE (e.symm v) (e.symm w)
    simp [a,evw]

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_two_core_labels
