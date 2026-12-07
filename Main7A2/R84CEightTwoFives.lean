import Main7A2.R84CEightLabelling
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem eight_clean_independent_of_two_fives (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (hf : ∀ c∈CleanSix G, neighboursIn G (degreeClass G 5) c=2) :
    ∀ c∈CleanSix G, ∀ d∈CleanSix G, ¬ G.Adj c d := by
  classical
  intro c hc' d hd e
  let R := (G.neighborFinset c).filter (fun v => v∈CleanSix G ∨ v∈degreeClass G 5)
  let W := (degreeClass G 5).filter (G.Adj c)
  have hR : R.card=2 := eight_clean_residual_row hc h2 hQ h3 h4 hc'
  have hW : W.card=2 := by
    have hh := hf c hc'
    rw [r35c_neighboursIn_card] at hh
    exact_mod_cast hh
  have hs : W⊆R := by
    intro v hv
    exact mem_filter.mpr ⟨(G.mem_neighborFinset c v).2 (mem_filter.mp hv).2,Or.inr (mem_filter.mp hv).1⟩
  have he : W=R := eq_of_subset_of_card_le hs (by omega)
  have hmem : d∈R := mem_filter.mpr ⟨(G.mem_neighborFinset c d).2 e,Or.inl hd⟩
  rw [← he] at hmem
  have hd5 := (mem_degreeClass G d 5).1 (mem_filter.mp hmem).1
  have hd6 := (mem_degreeClass G d 6).1 (mem_filter.mp hd).1
  omega

theorem eight_two_fives_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (h5 : (degreeClass G 5).card=2) : False := by
  classical
  let C := CleanSix G
  let W := degreeClass G 5
  have hC := (two_two_eight_saturation hc h2 hQ).1
  let ci : C ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)
  let wi : W ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h5)
  let wlabel (x : W) : Fin 4 := ⟨(wi x).val,by have := (wi x).isLt; omega⟩
  have winj : Function.Injective wlabel := by
    intro x y h
    have hh := congrArg Fin.val h
    change (wi x).val=(wi y).val at hh
    exact wi.injective (Fin.ext hh)
  have hf (c : V) (hc' : c∈C) : neighboursIn G W c=2 := by
    have he : W.filter (G.Adj c)=W := filter_eq_self.mpr (fun w hw => (eight_five_two_complete hc h2 hQ h3 h4 h5 w hw c hc').symm)
    rw [r35c_neighboursIn_card,he,h5]
    norm_num
  have hind := eight_clean_independent_of_two_fives hc h2 hQ h3 h4 hf
  apply eight_colour_of_residual hc h2 hQ h3 h4 1 ci.toEmbedding ⟨wlabel,winj⟩
  · intro x y e
    exact False.elim (hind x x.property y y.property e)
  · have ht : ∀ (i j : Fin 4), j.val<2 → allowed 1 (cleanLabel i) (fiveLabel j)=true := by decide
    intro x y _
    exact ht _ _ (wi y).isLt
  · have ht : ∀ (i j : Fin 4), i.val<2 → j.val<2 → i≠j → allowed 1 (fiveLabel i) (fiveLabel j)=true := by decide
    intro x y e
    exact ht _ _ (wi x).isLt (wi y).isLt (fun h => e.ne (congrArg Subtype.val (winj h)))

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.eight_clean_independent_of_two_fives
#print axioms Main7A2.SixDensityLocal.eight_two_fives_impossible
