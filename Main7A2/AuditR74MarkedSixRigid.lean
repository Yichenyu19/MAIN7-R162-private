import Main7A2.AuditR73FourCubicMixedClosed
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

/-- A marked six leg at a cubic support must take the complementary
colour in EVERY genuine root table. Proof by endpoint saturation,
without invoking the general Kierstead-path theorem. -/
theorem r74_marked_six_stem_rigid (hc : SevenCritical G)
    {x y s t : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 6) (ht : G.degree t = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y s) (g : (FanRoot G x y).Adj s t) :
    φ.colour f = γ := by
  classical
  by_contra hf
  have hsx : s ≠ x := by intro h; rw [h] at hs; omega
  have hsy : s ≠ y := f.ne.symm
  have htx : t ≠ x := by intro h; rw [h] at ht; omega
  have hty : t ≠ y := by intro h; rw [h] at ht; omega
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
  have countT := φ.degree_add_fanMissing e t
  simp only [ht,htx,hty,or_self,ite_false,Nat.add_zero] at countT
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour f}:Finset (Fin 7)).card < (φ.retainedMissing univ t).card by simp; omega)
  have htm := (mem_filter.mp hm).2
  have hmg : m ≠ γ := fun h => htγ (h ▸ htm)
  have hmc : m ≠ φ.colour f := fun h => hmn (by simp [h])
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

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r74_marked_six_stem_rigid
