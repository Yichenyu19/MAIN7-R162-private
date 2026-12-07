import Main7A2.R68CNearSevenFacts
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- A low neighbour on the common-coloured stem can be
recoloured into a different common colour while preserving
all other centre edges and every remote old common edge.
This closes the physical recolouring in CLMZ Case 1.2. -/
theorem common_low_stem_impossible (hG : ¬ HasKColouring G 7)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (h0 : G.degree z0 < 7) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t) (hf0 : T.col.colour f0 = T.gamma) : False := by
  classical
  have hf : T.col.colour f ≠ T.gamma := fun h =>
    T.col.proper f f0 hzz0 (h.trans hf0.symm)
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hcnt := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham : T.col.Missing z0 a := (mem_filter.mp ha).2
  have hag : a ≠ T.gamma := fun h =>
    ham f0.symm ((T.col.symmetric f0.symm).trans (hf0.trans h.symm))
  have ready : ∃ (U : Table G x y) (m : Fin 7),
      U.gamma = T.gamma ∧ U.col.Missing y m ∧ U.col.Missing z0 m ∧
      U.col.colour f0 = T.gamma ∧ U.col.colour f = T.col.colour f ∧
      U.col.colour g = T.gamma := by
    rcases palette R hG T hag with hax | hay
    · have hcy := T.col.degree_add_fanMissing R.edge y
      simp [R.dy] at hcy
      obtain ⟨m,hm⟩ := card_pos.mp
        (show 0 < (T.col.retainedMissing univ y).card by omega)
      have hmy := (mem_filter.mp hm).2
      have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
      obtain ⟨ψ,hx,hy,hstar,hkeep,_,_,hz⟩ :=
        r46c_generic_exterior_swap hG R.edge hz0x hz0y T.col hax hmy (.inl ham)
      let U : Table G x y := ⟨ψ,T.gamma,
        fun h => T.px ((hx _).1 h),fun h => T.py ((hy _).1 h)⟩
      exact ⟨U,m,rfl,(hy _).2 hmy,hz.2 ham,(hstar f0).trans hf0,hstar f,
        (hkeep g (hg.trans_ne hag.symm) (hg.trans_ne hmg.symm)).trans hg⟩
    · exact ⟨T,a,rfl,hay,ham,hf0,rfl,hg⟩
  obtain ⟨U,m,hU,hmy,hmz,h0U,hfU,hgU⟩ := ready
  have hmx : ¬ U.col.Missing x m := fun h => hG ⟨U.col.restoreEdge m h hmy⟩
  have hmγ : m ≠ T.gamma := fun h => U.py (hU.symm ▸ (h ▸ hmy))
  obtain ⟨ψ,hcol,hkeep,hmiss,_,_⟩ := r46c_generic_recolour U.col f0 hmy hmz
  have hxkeep : ∀ v (e : (FanRoot G x y).Adj x v), ψ.colour e = U.col.colour e := by
    intro v e
    apply hkeep e
    intro h
    have he := Sym2.eq_iff.mp h
    rcases he with h | h
    · exact R.edge.ne h.1
    · exact hz0x h.1.symm
  have hpx : ¬ ψ.Missing x m := by
    intro h
    apply hmx
    intro v e he
    exact h e ((hxkeep v e).trans he)
  let W : Table G x y := ⟨ψ,m,hpx,fun h => h f0 hcol⟩
  have hff : ψ.colour f = U.col.colour f := by
    apply hkeep f
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hzz0 h.2
    · exact hz0y h.1.symm
  have hgg : ψ.colour g = U.col.colour g := by
    apply hkeep g
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact f.ne h.1.symm
    · exact hzz0 h.1
  have hfm : W.col.colour f ≠ W.gamma := by
    change ψ.colour f ≠ m
    rw [hff]
    exact fun h => hmy f h
  have hnew := strong_arm R hG W hzx htx hty ht f g hfm
  change ψ.colour g = m at hnew
  exact hmγ (hnew.symm.trans (hgg.trans hgU))

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.common_low_stem_impossible
