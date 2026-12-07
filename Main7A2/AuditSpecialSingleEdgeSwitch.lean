import Main7A2.AuditSpecialLongGateway

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem endpointL {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem endpointR {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hb f hf).elim

/-- Normalize the low second stem endpoint so that it misses the
unique missing colour of the full root, keeping gamma at both roots. -/
theorem special_normalize_beta (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β)
    (e : (FanRoot G x y).Adj y s) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ¬ ψ.Missing x γ ∧ ¬ ψ.Missing y γ ∧ ψ.Missing y β ∧ ψ.Missing s β := by
  classical
  by_cases hb : φ.Missing s β
  · exact ⟨φ,hpx,hpy,hβ,hb⟩
  have hsy : s ≠ y := e.ne.symm
  have hd := φ.degree_add_fanMissing hxy s
  simp only [hsx,hsy,or_self,ite_false,Nat.add_zero] at hd
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ s).card by omega)
  have hms : φ.Missing s m := (mem_filter.mp hm).2
  have hne : m ≠ β := fun h => hb (h ▸ hms)
  have hγ : m ≠ γ := fun h => hms e.symm
    (((φ.symmetric e).symm.trans (second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e)).trans h.symm)
  have hycard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hycard
  have hyone : (φ.retainedMissing univ y).card ≤ 1 := by omega
  have hym : ¬ φ.Missing y m := by
    intro h
    exact hne (Finset.card_le_one.mp hyone m (by simp [retainedMissing,h])
      β (by simp [retainedMissing,hβ]))
  have hxm : φ.Missing x m := (root_coverage hc hxy hx hy φ γ hpx hpy m hγ).resolve_right hym
  have hxβ : ¬ φ.Missing x β := fun h => hc.no_seven_colour ⟨φ.restoreEdge β h hβ⟩
  have hlink : (φ.twoColour m β).Reachable x y := by
    by_contra hn
    let ρ := φ.kempeSwap m β y
    have hx' : ρ.Missing x m :=
      (φ.missing_kempeSwap_of_not_reachable m β m y x (fun h => hn h.symm)).2 hxm
    have hy' : ρ.Missing y m :=
      (φ.missing_kempeSwap m β m y y SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_left]; exact hβ)
    exact hc.no_seven_colour ⟨ρ.restoreEdge m hx' hy'⟩
  have hssep := φ.three_kempe_ends_separate hxy.ne hsx.symm hsy.symm
    (endpointL φ hxm hxβ) (endpointR φ hym hβ) (endpointL φ hms hb) hlink
  have hnx : ¬ (φ.twoColour m β).Reachable s x := fun h => hssep h.symm
  have hny : ¬ (φ.twoColour m β).Reachable s y := fun h => hnx (h.trans hlink.symm)
  let ψ := φ.kempeSwap m β s
  exact ⟨ψ,fun h => hpx ((φ.missing_kempeSwap_of_not_reachable m β γ s x hnx).1 h),
    fun h => hpy ((φ.missing_kempeSwap_of_not_reachable m β γ s y hny).1 h),
    (φ.missing_kempeSwap_of_not_reachable m β β s y hny).2 hβ,
    (φ.missing_kempeSwap m β β s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_right]; exact hms)⟩

/-- The single-edge gamma/beta exchange changes the common root
colour. A remote low arm would be forced to change despite lying
outside that physical component. -/
theorem special_no_remote_le_four_table (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w) : False := by
  classical
  have hcard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨β,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨ψ,hpx',hpy',hβ,hsβ⟩ :=
    special_normalize_beta hc hxy hx hy hs hsx φ γ β hpx hpy (mem_filter.mp hb).2 e
  have he := second_low_stem_gamma hc hxy hx hy hs hsx ψ γ hpx' hpy' e
  have hf : ψ.colour f ≠ γ := fun h => ψ.proper f e hws (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz ψ γ hpx' hpy' f hf g
  have hes : ψ.colour e.symm = γ := (ψ.symmetric e).symm.trans he
  have hsz : s ≠ z := by
    intro h
    subst z
    exact ψ.proper g e.symm f.ne.symm (hg.trans hes.symm)
  have hβγ : β ≠ γ := fun h => hpy' (h ▸ hβ)
  have hxβ : ¬ ψ.Missing x β := fun h => hc.no_seven_colour ⟨ψ.restoreEdge β h hβ⟩
  let H := ψ.twoColour β γ
  have closed {u v : V} (hu : u = y ∨ u = s) (hv : H.Adj u v) : v = y ∨ v = s := by
    rcases hu with rfl | rfl
    · rcases hv with ⟨a,ha | ha⟩
      · exact (hβ a ha).elim
      · right
        by_contra hn
        exact ψ.proper a e hn (ha.trans he.symm)
    · rcases hv with ⟨a,ha | ha⟩
      · exact (hsβ a ha).elim
      · left
        by_contra hn
        exact ψ.proper a e.symm hn (ha.trans hes.symm)
  have reach {v : V} (hv : Relation.ReflTransGen H.Adj y v) : v = y ∨ v = s := by
    induction hv with
    | refl => exact .inl rfl
    | tail _ h ih => exact closed ih h
  have hxout : ¬ H.Reachable y x := fun h =>
    (reach ((H.reachable_iff_reflTransGen y x).1 h)).elim hxy.ne (fun hh => hsx hh.symm)
  have hzout : ¬ H.Reachable y z := fun h =>
    (reach ((H.reachable_iff_reflTransGen y z).1 h)).elim hyz.symm hsz.symm
  let ρ := ψ.kempeSwap β γ y
  have hxρ : ¬ ρ.Missing x β := fun h =>
    hxβ ((ψ.missing_kempeSwap_of_not_reachable β γ β y x hxout).1 h)
  have hyρ : ¬ ρ.Missing y β := by
    intro h
    have hh := (ψ.missing_kempeSwap β γ β y y SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hpy' hh
  have hfρ : ρ.colour f ≠ β := by
    rw [ψ.kempeSwap_colour_of_reachable β γ f SimpleGraph.Reachable.rfl,
      Equiv.swap_apply_of_ne_of_ne (fun h => hβ f h) hf]
    exact fun h => hβ f h
  have hgρ : ρ.colour g = γ :=
    (ψ.kempeSwap_colour_of_not_reachable β γ g hzout).trans hg
  exact hβγ ((AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz
    ρ β hxρ hyρ f hfρ g).symm.trans hgρ)

theorem special_no_remote_le_four (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s) (e : G.Adj y s) (f : G.Adj y w) (g : G.Adj z w) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  exact special_no_remote_le_four_table hc hxy hx hy hs hsx hz hxw hxz hyz hws
    φ γ hpx hpy (fanRoot_adj_of_ne e.symm hsx e.ne.symm).symm
    (fanRoot_adj_of_ne f.symm hxw.symm f.ne.symm).symm
    (fanRoot_adj_of_ne g hxz.symm hyz.symm)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.special_normalize_beta
#print axioms Main7A2.AuditSpecial.special_no_remote_le_four_table
#print axioms Main7A2.AuditSpecial.special_no_remote_le_four
