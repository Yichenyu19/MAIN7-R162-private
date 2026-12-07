import Main7A2.AuditR74MarkedSixRigid
import Main7A2.NearOrbitPhysicalSlots
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
open AuditReceiver AuditTight NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r75_six_rigid_if_extra_missing (hc : SevenCritical G)
    {x y s t : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 6) (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y s) (g : (FanRoot G x y).Adj s t)
    (hchoice : ∃ m, φ.Missing t m ∧ m ≠ φ.colour f) :
    φ.colour f = γ := by
  classical
  by_contra hf
  have hsx : s ≠ x := by intro h; rw [h] at hs; omega
  have hsy : s ≠ y := f.ne.symm
  have hts : t ≠ s := g.ne.symm
  have countS := φ.degree_add_fanMissing e s
  simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at countS
  have hcardS : (φ.retainedMissing univ s).card ≤ 1 := by omega
  have hsg := six_stem_missing hc e hx hy hs φ γ hpx hpy f hf
  have presS (m : Fin 7) (hm : m ≠ γ) : ¬ φ.Missing s m := by
    intro h
    have he := card_le_one.mp hcardS m
      (show m ∈ φ.retainedMissing univ s by simp [retainedMissing,h])
      γ (by simp [retainedMissing,hsg])
    exact hm he
  have link {m : Fin 7} (hm : m ≠ γ) (hmc : m ≠ φ.colour f) :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧
        ¬ φ.Missing r γ ∧ (φ.twoColour m γ).Reachable s r := by
    rcases root_coverage hc e hx hy φ γ hpx hpy m hm with h | h
    · exact ⟨x,.inl rfl,h,hpx,six_stem_link hc e hx hy hs φ γ m hpx hpy f hf hmc.symm (.inl rfl) h⟩
    · exact ⟨y,.inr rfl,h,hpy,six_stem_link hc e hx hy hs φ γ m hpx hpy f hf hmc.symm (.inr rfl) h⟩
  have hbad (ψ : ProperEdgeColouring (FanRoot G x y) 7)
      (hpx' : ¬ ψ.Missing x γ) (hpy' : ¬ ψ.Missing y γ)
      (hf' : ψ.colour f ≠ γ) (htg : ψ.Missing t γ) : False := by
    have hsg' := six_stem_missing hc e hx hy hs ψ γ hpx' hpy' f hf'
    let d := ψ.colour g
    have hdg : d ≠ γ := fun h => hsg' g h
    have hdf : d ≠ ψ.colour f := by
      intro h
      exact ψ.proper g f.symm hty (h.trans (ψ.symmetric f.symm).symm)
    have hsd : ¬ ψ.Missing s d := fun h => h g rfl
    have htd : ¬ ψ.Missing t d := fun h => h g.symm (ψ.symmetric g.symm)
    obtain ⟨r,hr,hmr,hgr⟩ : ∃ r : V, (r = x ∨ r = y) ∧ ψ.Missing r d ∧ ¬ ψ.Missing r γ := by
      rcases root_coverage hc e hx hy ψ γ hpx' hpy' d hdg with h | h
      · exact ⟨x,.inl rfl,h,hpx'⟩
      · exact ⟨y,.inr rfl,h,hpy'⟩
    have hsr : s ≠ r := by rcases hr with rfl | rfl <;> assumption
    have htr : t ≠ r := by rcases hr with rfl | rfl <;> assumption
    have hl := six_stem_link hc e hx hy hs ψ γ d hpx' hpy' f hf' hdf.symm hr hmr
    exact ψ.three_kempe_ends_separate hsr g.ne htr.symm
      (endpoint_of_present_missing ψ hsd hsg')
      (endpoint_of_missing_present ψ hmr hgr)
      (endpoint_of_present_missing ψ htd htg) hl
      (show (ψ.twoColour d γ).Adj s t from ⟨g,.inl rfl⟩).reachable
  by_cases htγ : φ.Missing t γ
  · exact hbad φ hpx hpy hf htγ
  obtain ⟨m,htm,hmc⟩ := hchoice
  have hmg : m ≠ γ := fun h => htγ (h ▸ htm)
  obtain ⟨r,hr,hmr,hgr,hl⟩ := link hmg hmc
  have hsr : s ≠ r := by rcases hr with rfl | rfl <;> assumption
  have htr : t ≠ r := by rcases hr with rfl | rfl <;> assumption
  have hsep : ¬ (φ.twoColour m γ).Reachable s t :=
    φ.three_kempe_ends_separate hsr g.ne htr.symm
      (endpoint_of_present_missing φ (presS m hmg) hsg)
      (endpoint_of_missing_present φ hmr hgr)
      (endpoint_of_missing_present φ htm htγ) hl
  have hroot (v : V) (hv : v = x ∨ v = y) (hvm : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable t v := by
    have he : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hvm hmr⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmr hvm⟩)
      · exact hv.trans hr.symm
    intro h
    exact hsep (hl.trans (he ▸ h).symm)
  let ψ := φ.kempeSwap m γ t
  have keep (v : V) (hv : v = x ∨ v = y) (hvg : ¬ φ.Missing v γ) :
      ¬ ψ.Missing v γ := by
    intro h
    by_cases hreach : (φ.twoColour m γ).Reachable t v
    · have hh := (φ.missing_kempeSwap m γ γ t v hreach).1 h
      rw [Equiv.swap_apply_right] at hh
      exact hroot v hv hh hreach
    · exact hvg ((φ.missing_kempeSwap_of_not_reachable m γ γ t v hreach).1 h)
  have hf' : ψ.colour f ≠ γ := by
    have he := φ.kempeSwap_colour_of_not_reachable m γ f.symm (fun h => hsep h.symm)
    have he' : ψ.colour f = φ.colour f :=
      (ψ.symmetric f).trans (he.trans (φ.symmetric f.symm))
    exact he'.trans_ne hf
  have htg : ψ.Missing t γ :=
    (φ.missing_kempeSwap m γ γ t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact htm)
  exact hbad ψ (keep x (.inl rfl) hpx) (keep y (.inr rfl) hpy) hf' htg

/-- R66 D.2, six-tip case: allow any nonfull second end outside
the root pair, including a six-end with only one vacancy. -/
theorem r75_six_stem_rigid (hc : SevenCritical G)
    {x y s t : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 6)
    (ht : G.degree t < 7) (htx : t ≠ x) (hty : t ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y s) (g : (FanRoot G x y).Adj s t) :
    φ.colour f = γ := by
  classical
  by_contra hf
  by_cases hchoice : ∃ m, φ.Missing t m ∧ m ≠ φ.colour f
  · exact hf (r75_six_rigid_if_extra_missing hc e hx hy hs htx hty φ γ hpx hpy f g hchoice)
  let c := φ.colour f
  have countT := φ.degree_add_fanMissing e t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at countT
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by omega)
  have htm := (mem_filter.mp hm).2
  have hmc : m = c := by
    by_contra hn
    exact hchoice ⟨m,htm,hn⟩
  have htc : φ.Missing t c := hmc ▸ htm
  have hxc : φ.Missing x c := by
    rcases root_coverage hc e hx hy φ γ hpx hpy c hf with h | h
    · exact h
    · exact False.elim (h f rfl)
  have county := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at county
  obtain ⟨β,hβ⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hyβ := (mem_filter.mp hβ).2
  have hβc : β ≠ c := fun h => (h ▸ hyβ) f rfl
  have hβγ : β ≠ γ := fun h => hpy (h ▸ hyβ)
  have htβ : ¬ φ.Missing t β := fun h => hchoice ⟨β,h,hβc⟩
  obtain ⟨hawayX,hawayY⟩ := AuditReceiver.root_pair_endpoint_away hc e htx hty φ c β hxc hyβ (.inl ⟨htc,htβ⟩)
  let ψ := φ.kempeSwap c β t
  have hxγ : ¬ ψ.Missing x γ := fun h =>
    hpx ((AuditReceiver.kempe_missing_fixed_iff φ c β γ t x (Ne.symm (show φ.colour f ≠ γ from hf)) hβγ.symm).1 h)
  have hyγ : ¬ ψ.Missing y γ := fun h =>
    hpy ((AuditReceiver.kempe_missing_fixed_iff φ c β γ t y (Ne.symm (show φ.colour f ≠ γ from hf)) hβγ.symm).1 h)
  have hψf : ψ.colour f = c := φ.kempeSwap_colour_of_not_reachable c β f hawayY
  have htβ' : ψ.Missing t β :=
    (φ.missing_kempeSwap c β β t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact htc)
  have hnew := r75_six_rigid_if_extra_missing hc e hx hy hs htx hty ψ γ hxγ hyγ f g
    ⟨β,htβ',by rw [hψf]; exact hβc⟩
  exact hf (hψf.symm.trans hnew)

/-- R66 D.2, low tip case, proved by the same tight physical
projection rather than an external Kierstead-path premise. -/
theorem r75_low_stem_rigid (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y s) : φ.colour f = γ := by
  classical
  by_contra hf
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hys : H.Adj y s := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp f).1,?_⟩
    intro hm
    obtain ⟨q,hq⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hf hq
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    cubic_full_shave hc e hx hy φ γ hpx hpy
  have hF6 := fy s hys hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  have hle' : H.degree s ≤ G.degree s := SimpleGraph.degree_le_of_le (G.deleteEdges_le _)
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r75_six_rigid_if_extra_missing
#print axioms Main7A2.AuditSpecial.r75_six_stem_rigid
#print axioms Main7A2.AuditSpecial.r75_low_stem_rigid
