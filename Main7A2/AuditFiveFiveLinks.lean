import Main7A2.AuditFiveFiveCapacity

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_five_six_missing (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y s) (hf : φ.colour f ≠ γ) :
    φ.Missing s γ := by
  classical
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hys : H.Adj y s := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp f).1,?_⟩
    intro hm
    obtain ⟨ed,he⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hf he
  have hsx : s ≠ x := by intro h; subst s; omega
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    five_five_shave hc e hx hy φ γ hpx hpy
  have hf' := fy s hys hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  by_contra hp
  obtain ⟨w,ew,hw⟩ := φ.exists_colour_of_not_missing hp
  have hj : J.Adj s w := ⟨ew,hw⟩
  have hd := degree_deleteMatching_at
    (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
  change H.degree s + 1 = G.degree s at hd
  omega

private theorem swap_gamma_present {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (m γ : Fin 7) (s v : V)
    (hγ : ¬ φ.Missing v γ)
    (hsep : φ.Missing v m → ¬ (φ.twoColour m γ).Reachable s v) :
    ¬ (φ.kempeSwap m γ s).Missing v γ := by
  intro hm
  by_cases h : (φ.twoColour m γ).Reachable s v
  · have h' := (φ.missing_kempeSwap m γ γ s v h).1 hm
    exact hsep (by simpa only [Equiv.swap_apply_right] using h') h
  · exact hγ ((φ.missing_kempeSwap_of_not_reachable m γ γ s v h).1 hm)


theorem five_five_six_link (hc : SevenCritical G) {x y s r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s) (heγ : φ.colour e ≠ γ)
    (hem : φ.colour e ≠ m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable s r := by
  classical
  have hsg := five_five_six_missing hc hxy hx hy hs φ γ hpx hpy e heγ
  have hmg : m ≠ γ := by
    intro h
    subst m
    rcases hr with h | h
    · exact hpx (h ▸ hm)
    · exact hpy (h ▸ hm)
  have hsx : s ≠ x := by intro h; subst s; omega
  have hsy : s ≠ y := e.ne.symm
  have hsm : ¬ φ.Missing s m := by
    intro h
    have hcount := φ.degree_add_fanMissing hxy s
    simp only [hs, hsx, hsy, or_self, ite_false, Nat.add_zero] at hcount
    have hcard : (φ.retainedMissing univ s).card = 1 := by omega
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,h]
      · simp [retainedMissing,hsg]
    have hh := Finset.card_le_card hsub
    simp [hmg,hcard] at hh
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable s v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ s
  have hx' : ¬ ψ.Missing x γ := swap_gamma_present φ m γ s x hpx
    (hsep x (.inl rfl))
  have hy' : ¬ ψ.Missing y γ := swap_gamma_present φ m γ s y hpy
    (hsep y (.inr rfl))
  have he' : ψ.colour e = φ.colour e := by
    by_cases h : (φ.twoColour m γ).Reachable s y
    · rw [φ.kempeSwap_colour_of_reachable m γ e h]
      exact Equiv.swap_apply_of_ne_of_ne hem heγ
    · exact φ.kempeSwap_colour_of_not_reachable m γ e h
  have hmissing := five_five_six_missing hc hxy hx hy hs ψ γ hx' hy' e (he'.trans_ne heγ)
  have hsm' := (φ.missing_kempeSwap m γ γ s s SimpleGraph.Reachable.rfl).1 hmissing
  exact hsm (by simpa only [Equiv.swap_apply_right] using hsm')


/-- A shared support with a remote low endpoint must have the
common colour on the remote arm, irrespective of the two stems. -/
theorem five_five_common_arm (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj x w)
    (g : (FanRoot G x y).Adj w z) : φ.colour g = γ := by
  classical
  by_cases hf : φ.colour f = γ
  · have hf' := (φ.symmetric f).symm.trans hf
    have hj : φ.colour j ≠ γ := by
      intro h
      exact φ.proper j.symm f.symm e.ne
        (((φ.symmetric j).symm.trans h).trans hf'.symm)
    have he : FanRoot G x y = FanRoot G y x := by
      simp only [FanRoot, Sym2.eq_swap (a := x) (b := y)]
    let ψ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq he.symm)
    have ep (a b : V) (ed : (FanRoot G x y).Adj a b) :
        (FanRoot G y x).Adj a b := he ▸ ed
    have col (a b : V) (ed : (FanRoot G x y).Adj a b) :
        ψ.colour (ep a b ed) = φ.colour ed := by
      rfl
    have hp (v : V) (h : ¬ φ.Missing v γ) : ¬ ψ.Missing v γ := by
      intro hm
      apply h
      intro u ed hc'
      exact hm (ep v u ed) ((col v u ed).trans hc')
    have h := five_five_low_arm hc e.symm hy hx f.ne hyz hxz hz ψ γ
      (hp y hpy) (hp x hpx) (ep x w j) (ep w z g)
      (fun h => hj ((col x w j).symm.trans h))
    exact (col w z g).symm.trans h
  · exact five_five_low_arm hc e hx hy hxw hxz hyz hz φ γ hpx hpy f g hf

theorem five_five_common_arm_link (hc : SevenCritical G)
    {x y w z r : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj x w)
    (g : (FanRoot G x y).Adj w z)
    (hzm : φ.Missing z m) (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  have hleg := five_five_common_arm hc e hx hy hxw hxz hyz hz φ γ hpx hpy f j g
  have hmg : m ≠ γ := fun h => hzm g.symm ((φ.symmetric g).symm.trans (hleg.trans h.symm))
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable z v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ z
  have hx' := swap_gamma_present φ m γ z x hpx (hsep x (.inl rfl))
  have hy' := swap_gamma_present φ m γ z y hpy (hsep y (.inr rfl))
  have hleg' := five_five_common_arm hc e hx hy hxw hxz hyz hz ψ γ hx' hy' f j g
  have hzreach : (φ.twoColour m γ).Reachable z w :=
    (show (φ.twoColour m γ).Adj z w from ⟨g.symm,.inr ((φ.symmetric g).symm.trans hleg)⟩).reachable
  have hc' : ψ.colour g = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ g hzreach,hleg,Equiv.swap_apply_right]
  exact hmg (hc'.symm.trans hleg')

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_six_missing
#print axioms Main7A2.AuditSpecial.five_five_six_link
#print axioms Main7A2.AuditSpecial.five_five_common_arm
#print axioms Main7A2.AuditSpecial.five_five_common_arm_link
