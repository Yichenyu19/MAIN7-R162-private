import Main7A2.AdjacentPathOrbit

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

private theorem swap_fixes_uninvolved_colour {H : SimpleGraph V}
    (φ : ProperEdgeColouring H k) (c d : Fin k) (root : V)
    {v w : V} (e : H.Adj v w)
    (hc : φ.colour e ≠ c) (hd : φ.colour e ≠ d) :
    (φ.kempeSwap c d root).colour e = φ.colour e := by
  by_cases h : (φ.twoColour c d).Reachable root v
  · rw [φ.kempeSwap_colour_of_reachable c d e h,
      Equiv.swap_apply_of_ne_of_ne hc hd]
  · exact φ.kempeSwap_colour_of_not_reachable c d e h

/-- Physical transfer of the local orbit theorem for every k ≥ 5. -/
theorem triangle_no_three_edge_path {x a b z v : V}
    (hG : ¬ HasKColouring G k) (hk : 5 ≤ k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (L : TerminalLegs (triangleCore G x a b) z)
    (e₁ : (triangleCore G x a b).Adj a v)
    (e₂ : (triangleCore G x a b).Adj v L.first)
    (hwa : L.first ≠ a) (hvz : v ≠ z)
    (φ₀ : ProperEdgeColouring (triangleCore G x a b) k)
    (initial : ∃ α β, α ≠ β ∧ MissingPair φ₀ a α β ∧ MissingPair φ₀ b α β) : False := by
  classical
  obtain ⟨α,β,hαβ,ha₀,hb₀⟩ := initial
  let H := triangleCore G x a b
  let A : Finset (Fin k) := {α,β}
  let p := φ₀.colour e₁
  let Q (e f g : Fin k) : Prop :=
    ∃ φ : ProperEdgeColouring H k,
      MissingPair φ a α β ∧ MissingPair φ b α β ∧
      φ.colour e₁ = p ∧ φ.colour e₂ = e ∧ L.selected φ = f ∧ L.other φ = g
  have hA : A.card = 2 := by simp [A,hαβ]
  have hM (φ : ProperEdgeColouring H k) (ha : MissingPair φ a α β) (c : Fin k) :
      φ.Missing a c ↔ c ∈ A := by
    simpa only [A,Finset.mem_insert,Finset.mem_singleton] using ha c
  have hp : p ∉ A := by
    intro hm
    exact ((hM φ₀ ha₀ p).2 hm) e₁ rfl
  have avoid (φ : ProperEdgeColouring H k) (ha : MissingPair φ a α β)
      (hb : MissingPair φ b α β) {c d : Fin k}
      (hc : ¬ φ.Missing z c) (hd : φ.Missing z d) (cross : PathCross A c d) :
      ¬ (φ.twoColour c d).Reachable z a ∧ ¬ (φ.twoColour c d).Reachable z b := by
    have hc' : (¬ φ.Missing a c ∧ φ.Missing a d) ∨
        (φ.Missing a c ∧ ¬ φ.Missing a d) := by
      rcases cross with h | h
      · exact Or.inr ⟨(hM φ ha c).2 h.1,fun h' => h.2 ((hM φ ha d).1 h')⟩
      · exact Or.inl ⟨fun h' => h.1 ((hM φ ha c).1 h'),(hM φ ha d).2 h.2⟩
    exact triangle_cross_swap_avoids_pair hG iso φ ⟨α,β,hαβ,ha,hb⟩
      hab haz hbz hc hd hc'
  have hproper : ∀ {e f g}, Q e f g → e ≠ p ∧ e ≠ f ∧ f ≠ g := by
    intro e f g st
    obtain ⟨φ,ha,hb,hfirst,hmid,hf,hg⟩ := st
    have h₁ := φ.proper e₂ e₁.symm hwa
    rw [← φ.symmetric e₁,hmid,hfirst] at h₁
    have h₂ := φ.proper e₂.symm L.e₁.symm hvz
    rw [← φ.symmetric e₂,← φ.symmetric L.e₁,hmid] at h₂
    have h₂' : e ≠ f := by
      change φ.colour L.e₁ = f at hf
      simpa only [hf] using h₂
    have h₃ := L.selected_ne_other φ
    rw [hf,hg] at h₃
    exact ⟨h₁,h₂',h₃⟩
  let O : PathOrbit A p Q := {
    proper := hproper
    no_alternating := by
      intro e f g st he hfp hge
      have hprop := hproper st
      obtain ⟨φ,ha,hb,hfirst,hmid,hf,hg⟩ := st
      have hmz : φ.Missing z e := (L.missing_iff φ e).2 (by
        rw [hf,hg]
        exact ⟨hprop.2.1.symm,hge⟩)
      have hlast : φ.colour L.e₁.symm = p := by
        rw [← φ.symmetric L.e₁]
        exact hf.trans hfp
      exact triangle_no_alternating_three_edges hG iso φ ⟨α,β,hαβ,ha,hb⟩
        hab haz hbz e₁ e₂ L.e₁.symm p e hfirst hmid hlast ((hM φ ha e).2 he) hmz
    move_first := by
      intro e f g d st hdf hdg cross
      have hfg := (hproper st).2.2
      obtain ⟨φ,ha,hb,hfirst,hmid,hf,hg⟩ := st
      have hc : ¬ φ.Missing z f := by
        rw [← hf]
        exact L.selected_present φ
      have hd : φ.Missing z d := (L.missing_iff φ d).2 (by
        rw [hf,hg]
        exact ⟨hdf.symm,hdg.symm⟩)
      have hsep := avoid φ ha hb hc hd cross
      let ψ := φ.kempeSwap f d z
      have ha' : MissingPair ψ a α β := missingPair_swap_off φ ha hsep.1
      have hb' : MissingPair ψ b α β := missingPair_swap_off φ hb hsep.2
      have hfirst' : ψ.colour e₁ = p :=
        (φ.kempeSwap_colour_of_not_reachable f d e₁ hsep.1).trans hfirst
      have hf' : L.selected ψ = d := by
        unfold TerminalLegs.selected at hf ⊢
        rw [φ.kempeSwap_colour_of_reachable f d L.e₁ SimpleGraph.Reachable.rfl,
          hf,Equiv.swap_apply_left]
      have hg' : L.other ψ = g := by
        unfold TerminalLegs.other at hg ⊢
        rw [φ.kempeSwap_colour_of_reachable f d L.e₂ SimpleGraph.Reachable.rfl,
          hg,Equiv.swap_apply_of_ne_of_ne hfg.symm hdg.symm]
      refine ⟨ψ.colour e₂,⟨ψ,ha',hb',hfirst',rfl,hf',hg'⟩,?_,?_⟩
      · intro hef hed
        exact (swap_fixes_uninvolved_colour φ f d z e₂ (by rwa [hmid])
          (by rwa [hmid])).trans hmid
      · intro hed
        have r₁ : (φ.twoColour f d).Adj z L.first := ⟨L.e₁,Or.inl hf⟩
        have r₂ : (φ.twoColour f d).Adj L.first v :=
          ⟨e₂.symm,Or.inr ((φ.symmetric e₂).symm.trans (hmid.trans hed))⟩
        rw [φ.kempeSwap_colour_of_reachable f d e₂ (r₁.reachable.trans r₂.reachable),
          hmid,hed,Equiv.swap_apply_right]
    move_other := by
      intro e f g d st hdf hdg cross
      have hfg := (hproper st).2.2
      obtain ⟨φ,ha,hb,hfirst,hmid,hf,hg⟩ := st
      have hc : ¬ φ.Missing z g := by
        intro hm
        exact hm L.e₂ hg
      have hd : φ.Missing z d := (L.missing_iff φ d).2 (by
        rw [hf,hg]
        exact ⟨hdf.symm,hdg.symm⟩)
      have hsep := avoid φ ha hb hc hd cross
      let ψ := φ.kempeSwap g d z
      have ha' : MissingPair ψ a α β := missingPair_swap_off φ ha hsep.1
      have hb' : MissingPair ψ b α β := missingPair_swap_off φ hb hsep.2
      have hfirst' : ψ.colour e₁ = p :=
        (φ.kempeSwap_colour_of_not_reachable g d e₁ hsep.1).trans hfirst
      have hf' : L.selected ψ = f := by
        unfold TerminalLegs.selected at hf ⊢
        rw [φ.kempeSwap_colour_of_reachable g d L.e₁ SimpleGraph.Reachable.rfl,
          hf,Equiv.swap_apply_of_ne_of_ne hfg hdf.symm]
      have hg' : L.other ψ = d := by
        unfold TerminalLegs.other at hg ⊢
        rw [φ.kempeSwap_colour_of_reachable g d L.e₂ SimpleGraph.Reachable.rfl,
          hg,Equiv.swap_apply_left]
      refine ⟨ψ.colour e₂,⟨ψ,ha',hb',hfirst',rfl,hf',hg'⟩,?_,?_⟩
      · intro heg hed
        exact (swap_fixes_uninvolved_colour φ g d z e₂ (by rwa [hmid])
          (by rwa [hmid])).trans hmid
      · intro heg he hdp
        have r : (φ.twoColour g d).Adj a v := ⟨e₁,Or.inr (hfirst.trans hdp.symm)⟩
        have hnv : ¬ (φ.twoColour g d).Reachable z v :=
          fun h => hsep.1 (h.trans r.symm.reachable)
        exact (φ.kempeSwap_colour_of_not_reachable g d e₂ hnv).trans hmid
  }
  have st₀ : Q (φ₀.colour e₂) (L.selected φ₀) (L.other φ₀) :=
    ⟨φ₀,ha₀,hb₀,rfl,rfl,rfl,rfl⟩
  exact O.impossible hA hk hp st₀

end Main7A2
