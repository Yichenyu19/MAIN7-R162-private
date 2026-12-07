import Main7A2.FiveRestorationHelpers

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The saturated five-terminal case of the fixed A2 proof.
All recolouring takes place on the single actual terminal-deleted graph. -/
theorem five_terminal_patterns_impossible (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hall : fiveDonors G = donorSet G)
    {d e x i j k l : V} (hd : d ∈ donorSet G) (he : e ∈ donorSet G)
    (P : FiveDonorPattern G d x i j) (Q : FiveDonorPattern G e x k l)
    (L : TerminalLegs G x) (hda : G.Adj d L.first) (heb : G.Adj e L.second)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (henum : twoSet G = {x,i,j,k,l}) : False := by
  classical
  have hx := P.met_degree P.met_x
  have hi := P.met_degree P.met_i
  have hj := P.met_degree P.met_j
  have hk := Q.met_degree Q.met_i
  have hl := Q.met_degree Q.met_j
  obtain ⟨I₀⟩ := exists_legs_of_degree_two hi
  obtain ⟨J₀⟩ := exists_legs_of_degree_two hj
  obtain ⟨K⟩ := exists_legs_of_degree_two hk
  obtain ⟨M⟩ := exists_legs_of_degree_two hl
  obtain ⟨ψ⟩ := hc.edge_deletion_seven_colour L.e₁
  let φ := ψ.restrict (terminalCore_le_root G ((mem_twoSet G x).2 hx))
  obtain ⟨χ,hχ⟩ := terminalCore_parent_missing_labels G hc independent φ
  have hroot := root_restricted_labels G hc hx L ψ χ hχ
  have hI := other_labels_distinct G hc hx hi P.xi.symm L I₀ ψ χ hχ
  have hIJ := rigid_labels_eq G hc hx hi hj P.xi.symm P.xj.symm L I₀ J₀
    (P.rigid hc (cross d hd) L.e₁) ψ χ hχ
  have hKM := rigid_labels_eq G hc hx hk hl Q.xi.symm Q.xj.symm L K M
    (Q.rigid hc (cross e he) L.e₁) ψ χ hχ
  have hK := other_labels_distinct G hc hx hk Q.xi.symm L K ψ χ hχ
  have hM := other_labels_distinct G hc hx hl Q.xj.symm L M ψ χ hχ
  let p := χ L.first
  obtain ⟨I,J,hrp,hrs,hJ₁,hJ₂⟩ := orient_rigid_legs I₀ J₀ χ p hI hIJ
  let r := χ I.first
  let s := χ I.second
  obtain ⟨q,hqp,hqr,hqs,hqK₁,hqK₂⟩ :=
    fresh_of_five_labels p r s (χ K.first) (χ K.second)
  have hqM₁ : q ≠ χ M.first := by rcases hKM with h | h <;> rw [h.1] <;> assumption
  have hqM₂ : q ≠ χ M.second := by rcases hKM with h | h <;> rw [h.2] <;> assumption
  have label {y v : V} (hy : G.degree y = 2) (ev : G.Adj y v) (c : Fin 7) :
      φ.Missing v c ↔ c = χ v := hχ v ((mem_parentSet G v).2 ⟨y,hy,ev⟩) c
  have miss {y v : V} (hy : G.degree y = 2) (ev : G.Adj y v) :
      φ.Missing v (χ v) := (label hy ev _).2 rfl
  have neP {y z u v : V} (hy : G.degree y = 2) (hz : G.degree z = 2)
      (hn : y ≠ z) (eu : G.Adj y u) (ev : G.Adj z v) : u ≠ v :=
    different_terminal_parents_ne G hc hy hz hn eu ev
  have hab := neP hx hi P.xi L.e₁ I.e₁
  have hac := neP hx hi P.xi L.e₁ I.e₂
  have had := neP hx hj P.xj L.e₁ J.e₁
  have hae := neP hx hj P.xj L.e₁ J.e₂
  have hbc := I.distinct
  have hbd := neP hi hj P.ij I.e₁ J.e₁
  have hbe := neP hi hj P.ij I.e₁ J.e₂
  have hcd := neP hi hj P.ij I.e₂ J.e₁
  have hce := neP hi hj P.ij I.e₂ J.e₂
  have hde := J.distinct
  have hAa := L.distinct.symm
  have hAb := neP hx hi P.xi L.e₂ I.e₁
  have hAc := neP hx hi P.xi L.e₂ I.e₂
  have hAd := neP hx hj P.xj L.e₂ J.e₁
  have hAe := neP hx hj P.xj L.e₂ J.e₂
  have twin {v : V} (hv : G.Adj i v ∨ G.Adj j v) :
      ∀ w, (terminalCore G).Adj L.first w ↔ (terminalCore G).Adj v w :=
    saturated_side_twins G hc independent cross kite hall hd he P Q L hda heb henum hv
  have htab := twin (Or.inl I.e₁)
  have htcd (w : V) := (twin (Or.inl I.e₂) w).symm.trans (twin (Or.inr J.e₁) w)
  have htce (w : V) := (twin (Or.inl I.e₂) w).symm.trans (twin (Or.inr J.e₂) w)
  obtain ⟨φ',f,b',c',d',e',ma,mb,mc,md,me,hnI,hnJ,hfA,hkeep,hne⟩ :=
    five_parent_balance_assign hab hac had hae hbc hbd hbe hcd hce hde
      hAa hAb hAc hAd hAe htab htcd htce φ χ hrp hrs (Ne.symm hqp) (Ne.symm hqr)
      (miss hx L.e₁) (miss hi I.e₁) (miss hi I.e₂)
      ((label hj J.e₁ r).2 hJ₁.symm) ((label hj J.e₂ s).2 hJ₂.symm)
      ((label hx L.e₂ p).2 hroot) hroot.symm
      (fun h => hqp ((label hx L.e₁ q).1 h))
      (fun h => hqs ((label hi I.e₂ q).1 h))
      (fun h => hqs (((label hj J.e₂ q).1 h).trans hJ₂))
      (fun h => hqp (((label hx L.e₂ q).1 h).trans hroot.symm))
  let χ' (v : V) : Fin 7 := if v = L.first then r else if v = I.first then b'
    else if v = I.second then c' else if v = J.first then d' else if v = J.second then e'
    else f v
  have ca : χ' L.first = r := by simp [χ']
  have cb : χ' I.first = b' := by simp [χ',hab.symm]
  have cc : χ' I.second = c' := by simp [χ',hac.symm,hbc.symm]
  have cd : χ' J.first = d' := by simp [χ',had.symm,hbd.symm,hcd.symm]
  have ce : χ' J.second = e' := by simp [χ',hae.symm,hbe.symm,hce.symm,hde.symm]
  have outside {v : V} (hva : v ≠ L.first) (hvb : v ≠ I.first)
      (hvc : v ≠ I.second) (hvd : v ≠ J.first) (hve : v ≠ J.second) :
      χ' v = f v := by simp [χ',hva,hvb,hvc,hvd,hve]
  have cA : χ' L.second = p := (outside hAa hAb hAc hAd hAe).trans hfA
  have mA : φ'.Missing L.second (χ' L.second) := by
    rw [outside hAa hAb hAc hAd hAe]
    exact hkeep _ hAa hAb hAc hAd hAe (miss hx L.e₂)
  have outer {y : V} (hy : G.degree y = 2)
      (hyx : y ≠ x) (hyi : y ≠ i) (hyj : y ≠ j)
      (C : TerminalLegs G y)
      (hpair : χ C.first ≠ χ C.second)
      (hq₁ : q ≠ χ C.first) (hq₂ : q ≠ χ C.second) :
      φ'.Missing C.first (χ' C.first) ∧ φ'.Missing C.second (χ' C.second) ∧
        χ' C.first ≠ χ' C.second := by
    have away {v : V} (ev : G.Adj y v) :
        χ' v = f v ∧ φ'.Missing v (f v) := by
      have hv₁ := neP hy hx hyx ev L.e₁
      have hv₂ := neP hy hi hyi ev I.e₁
      have hv₃ := neP hy hi hyi ev I.e₂
      have hv₄ := neP hy hj hyj ev J.e₁
      have hv₅ := neP hy hj hyj ev J.e₂
      exact ⟨outside hv₁ hv₂ hv₃ hv₄ hv₅,
        hkeep v hv₁ hv₂ hv₃ hv₄ hv₅ (miss hy ev)⟩
    obtain ⟨h₁,m₁⟩ := away C.e₁
    obtain ⟨h₂,m₂⟩ := away C.e₂
    rw [h₁,h₂]
    exact ⟨m₁,m₂,hne _ _ (Ne.symm hq₁) (Ne.symm hq₂) hpair⟩
  have gL : φ'.Missing L.first (χ' L.first) ∧ φ'.Missing L.second (χ' L.second) ∧
      χ' L.first ≠ χ' L.second := by
    rw [ca,cA]
    exact ⟨ma,by simpa only [cA] using mA,hrp⟩
  have gI : φ'.Missing I.first (χ' I.first) ∧ φ'.Missing I.second (χ' I.second) ∧
      χ' I.first ≠ χ' I.second := by rw [cb,cc]; exact ⟨mb,mc,hnI⟩
  have gJ : φ'.Missing J.first (χ' J.first) ∧ φ'.Missing J.second (χ' J.second) ∧
      χ' J.first ≠ χ' J.second := by rw [cd,ce]; exact ⟨md,me,hnJ⟩
  have gK := outer hk Q.xi.symm hik.symm hjk.symm K hK hqK₁ hqK₂
  have gM := outer hl Q.xj.symm hil.symm hjl.symm M hM hqM₁ hqM₂
  apply hc.no_seven_colour
  apply restore_from_leg_assignments hc φ' χ'
  intro y hy
  rw [henum] at hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with h | h | h | h | h
  · subst y; exact ⟨L,gL⟩
  · subst y; exact ⟨I,gI⟩
  · subst y; exact ⟨J,gJ⟩
  · subst y; exact ⟨K,gK⟩
  · subst y; exact ⟨M,gM⟩

end Main7A2
