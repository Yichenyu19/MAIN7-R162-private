import Main7A2.R85CCubicTable
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A colouring of the finite residual interface extends to the actual
graph by labeling its two owners and their paired private supports. -/
theorem cubic_colour_of_residual (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a0 b0 : V} (ha0 : G.degree a0=3) (hb0 : G.degree b0=5) (e0 : G.Adj b0 a0)
    (ci : (CleanSix G) ↪ Fin 4)
    (wi : (CubicCore G a0 b0) ↪ Fin 4)
    (hCW : ∀ (x : CleanSix G) (y : CubicCore G a0 b0), G.Adj x y →
      CubicTable.allowed (cleanLabel (ci x)) (fiveLabel (wi y))=true) : False := by
  classical
  let A := degreeClass G 2
  let S := TwoSupports G
  let C := CleanSix G
  let W := CubicCore G a0 b0
  let aidx : A ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h2)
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
  have hwA (w : V) (hw : w∈W) : w∉A := (cubic_core_disjoint hc ha0 hb0 w hw).1
  have hwS (w : V) (hw : w∈W) : w∉S := (cubic_core_disjoint hc ha0 hb0 w hw).2.1
  have hwC (w : V) (hw : w∈W) : w∉C := (cubic_core_disjoint hc ha0 hb0 w hw).2.2
  have hcover (w : V) : w∈A ∨ w∈S ∨ w∈C ∨ w∈W :=
    cubic_core_cover hc h2 hQ ha0 hb0 e0 w
  have hCC := (cubic_clean_core_rows hc h2 hQ ha0 hb0 e0).2
  have hSW {q w : V} (hq : q∈S) (hw : w∈W) : ¬G.Adj q w :=
    cubic_core_avoids_support hc h2 hQ ha0 hb0 hq hw
  let lab (v : V) : Fin 14 :=
    if ha : v∈A then ownerLabel (aidx ⟨v,ha⟩)
    else if hs : v∈S then supportLabel (aidx (own ⟨v,hs⟩)) (slot ⟨v,hs⟩)
    else if hc' : v∈C then cleanLabel (ci ⟨v,hc'⟩)
    else fiveLabel (wi ⟨v,(((hcover v).resolve_left ha).resolve_left hs).resolve_left hc'⟩)
  have labA {v : V} (hv : v∈A) : lab v = ownerLabel (aidx ⟨v,hv⟩) := by
    simp [lab,hv]
  have labS {v : V} (hv : v∈S) :
      lab v = supportLabel (aidx (own ⟨v,hv⟩)) (slot ⟨v,hv⟩) := by
    have hn : v∉A := fun h => haS v h hv
    simp [lab,hn,hv]
  have labC {v : V} (hv : v∈C) : lab v = cleanLabel (ci ⟨v,hv⟩) := by
    have hn : v∉A := fun h => haC v h hv
    have hs : v∉S := fun h => hsC v h hv
    simp [lab,hn,hs,hv]
  have labW {v : V} (hv : v∈W) : lab v = fiveLabel (wi ⟨v,hv⟩) := by
    simp [lab,hwA v hv,hwS v hv,hwC v hv]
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
    have hval := congrArg Fin.val he
    rcases hcover v with hv | hv | hv | hv <;> rcases hcover w with hw | hw | hw | hw
    all_goals first | rw [labA hv] at hval | rw [labS hv] at hval | rw [labC hv] at hval | rw [labW hv] at hval
    all_goals first | rw [labA hw] at hval | rw [labS hw] at hval | rw [labC hw] at hval | rw [labW hw] at hval
    all_goals simp only [ownerLabel,supportLabel,cleanLabel,fiveLabel] at hval
    · exact congrArg Subtype.val (aidx.injective (Fin.ext hval))
    · have h1 := (aidx ⟨v,hv⟩).isLt
      omega
    · have h1 := (aidx ⟨v,hv⟩).isLt
      omega
    · have h1 := (aidx ⟨v,hv⟩).isLt
      omega
    · have h1 := (aidx ⟨w,hw⟩).isLt
      omega
    · have hv1 := (slot ⟨v,hv⟩).isLt
      have hw1 := (slot ⟨w,hw⟩).isLt
      have ha : aidx (own ⟨v,hv⟩)=aidx (own ⟨w,hw⟩) := Fin.ext (by omega)
      have hs : slot ⟨v,hv⟩=slot ⟨w,hw⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (suppinj (v:=⟨v,hv⟩) (w:=⟨w,hw⟩) (Prod.ext ha hs))
    · have hv1 := (aidx (own ⟨v,hv⟩)).isLt
      have hv2 := (slot ⟨v,hv⟩).isLt
      omega
    · have hv1 := (aidx (own ⟨v,hv⟩)).isLt
      have hv2 := (slot ⟨v,hv⟩).isLt
      omega
    · have h1 := (aidx ⟨w,hw⟩).isLt
      omega
    · have hw1 := (aidx (own ⟨w,hw⟩)).isLt
      have hw2 := (slot ⟨w,hw⟩).isLt
      omega
    · have hh : ci ⟨v,hv⟩=ci ⟨w,hw⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (ci.injective hh)
    · have hv1 := (ci ⟨v,hv⟩).isLt
      omega
    · have h1 := (aidx ⟨w,hw⟩).isLt
      omega
    · have hw1 := (aidx (own ⟨w,hw⟩)).isLt
      have hw2 := (slot ⟨w,hw⟩).isLt
      omega
    · have hw1 := (ci ⟨w,hw⟩).isLt
      omega
    · have hh : wi ⟨v,hv⟩=wi ⟨w,hw⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (wi.injective hh)
  have hAS {a q : V} (ha : a∈A) (hq : q∈S) (e : G.Adj a q) :
      own ⟨q,hq⟩=⟨a,ha⟩ := by
    apply Subtype.ext
    exact support_owner_unique hc ((mem_degreeClass G a 2).1 ha)
      ((mem_degreeClass G (own ⟨q,hq⟩) 2).1 (own ⟨q,hq⟩).property) e (ownEdge ⟨q,hq⟩)
  have hedges (v w : V) (e : G.Adj v w) : CubicTable.allowed (lab v) (lab w)=true := by
    rcases hcover v with hv | hv | hv | hv <;> rcases hcover w with hw | hw | hw | hw
    · have h := two_owner_full hc ((mem_degreeClass G v 2).1 hv) e
      have h' := (mem_degreeClass G w 2).1 hw
      omega
    · rw [labA hv,labS hw,hAS hv hw e]
      exact CubicTable.owner_support _ _
    · have hs : w∈S := two_support_mem.mpr ⟨v,(mem_degreeClass G v 2).1 hv,e⟩
      exact False.elim (hsC w hs hw)
    · exact False.elim (hwS w hw (two_support_mem.mpr ⟨v,(mem_degreeClass G v 2).1 hv,e⟩))
    · rw [CubicTable.allowed_symm,labS hv,labA hw,hAS hw hv e.symm]
      exact CubicTable.owner_support _ _
    · have ha : own ⟨v,hv⟩=own ⟨w,hw⟩ := by
        apply Subtype.ext
        exact two_support_edge_same_owner hc
          ((mem_degreeClass G (own ⟨v,hv⟩) 2).1 (own ⟨v,hv⟩).property)
          ((mem_degreeClass G (own ⟨w,hw⟩) 2).1 (own ⟨w,hw⟩).property)
          (ownEdge ⟨v,hv⟩) (ownEdge ⟨w,hw⟩) e
      have hn : slot ⟨v,hv⟩≠slot ⟨w,hw⟩ := by
        intro h
        exact e.ne (congrArg Subtype.val (suppinj (Prod.ext (congrArg aidx ha) h)))
      rw [labS hv,labS hw,ha]
      exact CubicTable.support_pair _ _ _ hn
    · rw [labS hv,labC hw]
      exact CubicTable.support_clean _ _ _
    · exact False.elim (hSW hv hw e)
    · have hs : v∈S := two_support_mem.mpr ⟨w,(mem_degreeClass G w 2).1 hw,e.symm⟩
      exact False.elim (hsC v hs hv)
    · rw [CubicTable.allowed_symm,labC hv,labS hw]
      exact CubicTable.support_clean _ _ _
    · rw [labC hv,labC hw]
      exact False.elim (hCC v hv w hw e)
    · rw [labC hv,labW hw]
      exact hCW ⟨v,hv⟩ ⟨w,hw⟩ e
    · exact False.elim (hwS v hv (two_support_mem.mpr ⟨w,(mem_degreeClass G w 2).1 hw,e.symm⟩))
    · exact False.elim (hSW hw hv e.symm)
    · rw [CubicTable.allowed_symm,labW hv,labC hw]
      exact hCW ⟨w,hw⟩ ⟨v,hv⟩ e.symm
    · rw [labW hv,labW hw]
      exact CubicTable.core_complete _ _ (fun h => e.ne (congrArg Subtype.val (wi.injective h)))
  exact hc.no_six_colour (CubicTable.colour_of_labels ⟨lab,hinj⟩ hedges)

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.cubic_colour_of_residual
