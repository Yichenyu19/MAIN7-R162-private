import Main7A2.CollabOneTwoZeroCovered
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem countTrue_eq_card {n : Nat} (f : Fin n → Bool) :
    countTrue f=((univ : Finset (Fin n)).filter (fun i => f i=true)).card := by
  classical
  let L := (List.finRange n).filter f
  have h : L.toFinset=(univ : Finset (Fin n)).filter (fun i => f i=true) := by
    ext i
    simp [L]
  have hn : L.Nodup := (List.nodup_finRange n).filter f
  rw [← h,List.toFinset_card_of_nodup hn]
  rfl

theorem indexed_countTrue {n : Nat} (B : Finset V) (e : Fin n ≃ B)
    (P : V → Prop) [DecidablePred P] :
    countTrue (fun i => decide (P (e i)))=(B.filter P).card := by
  classical
  rw [countTrue_eq_card]
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let T := (univ : Finset (Fin n)).filter (fun i => decide (P (e i))=true)
  have he : T.map f=B.filter P := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨(e i).property,of_decide_eq_true (mem_filter.mp hi).2⟩
    · intro hv
      obtain ⟨hvB,hp⟩ := mem_filter.mp hv
      refine mem_map.mpr ⟨e.symm ⟨v,hvB⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp [hp]
      · change (e (e.symm ⟨v,hvB⟩):V)=v
        rw [Equiv.apply_symm_apply]
  have hh := congrArg Finset.card he
  rw [card_map] at hh
  exact hh

theorem one_two_zero_residual_labels (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=0) :
    ∃ m∈tables0, ∃ p : (OneTwoResidual G) ↪ Fin 16,
      (∀ v : OneTwoResidual G, (v:V)∈activeSix G → (p v).val<3) ∧
      (∀ v : OneTwoResidual G, (v:V)∈CleanSix G → (p v).val ≥ 3 ∧ (p v).val<7) ∧
      (∀ v w : OneTwoResidual G, G.Adj v w → digit m (p v) (p w)≠0) := by
  classical
  let R := activeSix G
  let C := CleanSix G
  let B := OneTwoResidual G
  obtain ⟨_,hC,hR⟩ := one_two_populations hc h2 hQ hbad
  have h5e : degreeClass G 5=∅ := card_eq_zero.mp h5
  have hB : B=R∪C := by simp [B,R,C,OneTwoResidual,h5e]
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
  have hdeg (i : Fin 7) : countTrue (a i)=4 := by
    change countTrue (fun j => decide (G.Adj (e i : V) (e j : V)))=4
    rw [indexed_countTrue B e (G.Adj (e i : V))]
    have h : neighboursIn G B (e i : V)=4 := by
      change neighboursIn G B (dec i : V)=4
      by_cases hi : i.val<3
      · exact one_two_active_residual_degree hc h2 hQ hbad (hr i hi)
      · exact one_two_clean_residual_degree hc h2 hQ hbad (hc' i hi)
    rw [r35c_neighboursIn_card] at h
    exact_mod_cast h
  obtain ⟨m,hm,p,hpR,hpC,hpE⟩ := zero_matrix_covered a haS haD hdeg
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
#print axioms Main7A2.Collab.indexed_countTrue
#print axioms Main7A2.Collab.one_two_zero_residual_labels
