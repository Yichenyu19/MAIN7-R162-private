import Main7A2.R49CFShaveFinish
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The exact F geometry closes after shaving the other common
colour. It does not require the general 4--7--4 triangle lemma. -/
theorem r49c_F_geometry_impossible (hc : SevenCritical G)
    {x y z a u v : V} (e : G.Adj x y)
    (hx : G.degree x = 7) (hy : G.degree y = 4) (hz : G.degree z = 4)
    (ha : G.degree a = 7) (hyz : y ≠ z) (hxa : x ≠ a)
    (huv : u ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hau : a ≠ u) (hav : a ≠ v)
    (exz : G.Adj x z) (eya : G.Adj y a) (eaz : G.Adj a z)
    (exu : G.Adj x u) (euz : G.Adj u z)
    (exv : G.Adj x v) (evz : G.Adj v z)
    (hprivate : ∀ r, G.Adj y r → r ≠ x → r ≠ a →
      G.degree r = 7 ∧ G.Adj x r ∧ G.Adj r a ∧ ¬ G.Adj z r) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hxz : x ≠ z := exz.ne
  have hya : y ≠ a := eya.ne
  let l := (fanRoot_adj_of_ne exz.symm hxz.symm hyz.symm).symm
  let b := (fanRoot_adj_of_ne eya.symm hxa.symm hya.symm).symm
  let j := fanRoot_adj_of_ne eaz hxa.symm hya.symm
  let g := (fanRoot_adj_of_ne exu.symm exu.ne.symm hyu.symm).symm
  let k := fanRoot_adj_of_ne euz exu.ne.symm hyu.symm
  let g' := (fanRoot_adj_of_ne exv.symm exv.ne.symm hyv.symm).symm
  let k' := fanRoot_adj_of_ne evz exv.ne.symm hyv.symm
  obtain ⟨c,d,hcd,hpal,hl,ht⟩ := r49c_double_triangle_colours hc e hx hy hyz hyu hyv
    (by omega) huv φ l g k g' k'
  have hcR : c ∈ commonPresent φ := by rw [hpal]; simp
  have hdR : d ∈ commonPresent φ := by rw [hpal]; simp
  have hjc : φ.colour j ≠ c := by
    intro h
    exact φ.proper j.symm l.symm hxa.symm
      ((φ.symmetric j.symm).trans (h.trans (hl.symm.trans (φ.symmetric l.symm).symm)))
  have hjd : φ.colour j ≠ d := by
    intro h
    rcases ht with ht | ht
    · exact φ.proper j.symm k'.symm hav
        ((φ.symmetric j.symm).trans (h.trans (ht.2.1.symm.trans (φ.symmetric k'.symm).symm)))
    · exact φ.proper j.symm k.symm hau
        ((φ.symmetric j.symm).trans (h.trans (ht.2.1.symm.trans (φ.symmetric k.symm).symm)))
  have hjR : φ.colour j ∉ commonPresent φ := by rw [hpal]; simp [hjc,hjd]
  have hbR : φ.colour b ∈ commonPresent φ := by
    by_contra h
    have hh := four_seven_double_arm_full hc e hx hy hxa hxz hyz φ b j h hjR
    have hle := SimpleGraph.degree_le_of_le
      (common_retained_le e φ (univ \ commonPresent φ)) (v := z)
    omega
  have hcount := φ.degree_add_fanMissing e x
  simp only [hx,true_or,ite_true] at hcount
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hmx := (mem_filter.mp hm).2
  have hmy : ¬ φ.Missing y m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hmx h⟩
  obtain ⟨r,f,hf⟩ := φ.exists_colour_of_not_missing hmy
  have hxr : x ≠ r := by
    intro h
    subst r
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hra : r ≠ a := by
    intro h
    subst r
    exact (mem_filter.mp hbR).2.1 (hf.symm ▸ hmx)
  obtain ⟨hr7,exr,era,hnzr⟩ := hprivate r (fanRoot_adj_iff.mp f).1 hxr.symm hra
  have hrz : r ≠ z := by intro h; rw [h,hz] at hr7; omega
  have hru : r ≠ u := fun h => hnzr (h ▸ euz.symm)
  have hrv : r ≠ v := fun h => hnzr (h ▸ evz.symm)
  have hfx : φ.Missing x (φ.colour f) := hf.symm ▸ hmx
  have hbd : φ.colour b = d := by
    rw [hpal,mem_insert,mem_singleton] at hbR
    rcases hbR with h | h
    · exact False.elim (r46c_four_shave_two_bad hc e hx hy hxr hxa hra (.inl rfl)
        hxz hyz hyz (by omega) (by omega) φ hdR f l b j hfx
        (hl.trans_ne hcd) (h.trans_ne hcd) hjd)
    · exact h
  let t := fanRoot_adj_of_ne era hxr.symm f.ne.symm
  let n := (fanRoot_adj_of_ne exr.symm hxr.symm f.ne.symm).symm
  have htd : φ.colour t ≠ d := by
    intro h
    exact φ.proper t.symm b.symm f.ne.symm
      ((φ.symmetric t.symm).trans (h.trans (hbd.symm.trans (φ.symmetric b.symm).symm)))
  have hnd : φ.colour n ≠ d := by
    intro h
    rcases ht with ht | ht
    · exact φ.proper n g hru (h.trans ht.1.symm)
    · exact φ.proper n g' hrv (h.trans ht.1.symm)
  have hdz := r49c_double_triangle_present hc e hx hy hyz hyu hyv
    (by omega) huv φ l g k g' k' d hdR
  exact r49c_F_shave_finish hc e hx hy hz hxr hxa hxz hya hyz hrz φ hdR hdz
    f t j l n hfx htd hjd (hl.trans_ne hcd) hnd

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_F_geometry_impossible
