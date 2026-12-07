import Main7A2.CollabOneTwoFourNormalize
open Main7 Finset Main7A2.AuditParity
noncomputable section
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem canonical_physical_R4 (S : Finset V) (e : Fin 3 ≃ S) (t : Fin 3)
    (h : internalEdges G S = if t.val=0 then 2 else 3) :
    ∃ e' : Fin 3 ≃ S, ∀ i j,
      decide (G.Adj (e' i : V) (e' j : V))=canonR4 t i j := by
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hd : ∀ x, ¬G.Adj x x := by intro x h; simpa using h
  obtain ⟨p,hp⟩ := canonical_R4 t (graphCode3 (G:=G) S e)
    ((graphCode3_edgeCount (G:=G) S e).trans h)
  refine ⟨p.trans e,fun i j => ?_⟩
  exact (graphCode3_exact (G:=G) S e hs hd (p i) (p j)).symm.trans (hp i j)

theorem canonical_physical_W4 (S : Finset V) (e : Fin 4 ≃ S) (t : Fin 3)
    (h : internalEdges G S = if t.val=1 then 5 else 6) :
    ∃ e' : Fin 4 ≃ S, ∀ i j,
      decide (G.Adj (e' i : V) (e' j : V))=canonW4 t i j := by
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hd : ∀ x, ¬G.Adj x x := by intro x h; simpa using h
  obtain ⟨p,hp⟩ := canonical_W4 t (graphCode4 (G:=G) S e)
    ((graphCode4_edgeCount (G:=G) S e).trans h)
  refine ⟨p.trans e,fun i j => ?_⟩
  exact (graphCode4_exact (G:=G) S e hs hd (p i) (p j)).symm.trans (hp i j)

theorem canonical_physical_C4 (S : Finset V) (e : Fin 4 ≃ S) (t : Fin 3)
    (h : internalEdges G S = if t.val=2 then 1 else 0) :
    ∃ e' : Fin 4 ≃ S, ∀ i j,
      decide (G.Adj (e' i : V) (e' j : V))=canonC4 t i j := by
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hd : ∀ x, ¬G.Adj x x := by intro x h; simpa using h
  obtain ⟨p,hp⟩ := canonical_C4 t (graphCode4 (G:=G) S e)
    ((graphCode4_edgeCount (G:=G) S e).trans h)
  refine ⟨p.trans e,fun i j => ?_⟩
  exact (graphCode4_exact (G:=G) S e hs hd (p i) (p j)).symm.trans (hp i j)

theorem one_two_four_canonical_physical (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=4) :
    ∃ (t : Fin 3) (er : Fin 3 ≃ activeSix G) (ec : Fin 4 ≃ CleanSix G)
        (ew : Fin 4 ≃ degreeClass G 5),
      (∀ i j, decide (G.Adj (er i : V) (er j : V))=canonR4 t i j) ∧
      (∀ i j, decide (G.Adj (ec i : V) (ec j : V))=canonC4 t i j) ∧
      (∀ i j, decide (G.Adj (ew i : V) (ew j : V))=canonW4 t i j) := by
  obtain ⟨_,hC,hR⟩ := one_two_populations hc h2 hQ hbad
  let er : Fin 3 ≃ activeSix G :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hR)).symm
  let ec : Fin 4 ≃ CleanSix G :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)).symm
  let ew : Fin 4 ≃ degreeClass G 5 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h5)).symm
  have hp := one_two_four_internal_profile hc h2 hQ hbad h5
  dsimp only at hp
  have ht : ∃ t : Fin 3,
      internalEdges G (activeSix G) = (if t.val=0 then 2 else 3) ∧
      internalEdges G (degreeClass G 5) = (if t.val=1 then 5 else 6) ∧
      internalEdges G (CleanSix G) = (if t.val=2 then 1 else 0) := by
    rcases hp with h|h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,by simpa using h⟩
  obtain ⟨t,hr,hw,hc'⟩ := ht
  obtain ⟨er',her⟩ := canonical_physical_R4 (G:=G) _ er t hr
  obtain ⟨ew',hew⟩ := canonical_physical_W4 (G:=G) _ ew t hw
  obtain ⟨ec',hec⟩ := canonical_physical_C4 (G:=G) _ ec t hc'
  exact ⟨t,er',ec',ew',her,hec,hew⟩
end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_four_canonical_physical
