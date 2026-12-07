import Main7A2.R35CRetainedLowCapacity

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditReceiver
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any third physical endpoint of a root pair is outside both roots'
complete two-colour component. -/
theorem root_pair_endpoint_away (hc : SevenCritical G) {x y z : V}
    (e : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (a b : Fin 7)
    (ha : φ.Missing x a) (hb : φ.Missing y b)
    (hz : (φ.Missing z a ∧ ¬ φ.Missing z b) ∨
      (¬ φ.Missing z a ∧ φ.Missing z b)) :
    ¬ (φ.twoColour a b).Reachable z x ∧
      ¬ (φ.twoColour a b).Reachable z y := by
  have hxb : ¬ φ.Missing x b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b h hb⟩
  have hya : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a ha h⟩
  have hl := φ.reachable_missing_of_uncolourable hc.no_seven_colour a b ha hb
  have hzsep : ¬ (φ.twoColour a b).Reachable x z := by
    apply φ.three_kempe_ends_separate e.ne hzx.symm hzy.symm
      (NearOrbit.endpoint_of_missing_present φ ha hxb)
      (NearOrbit.endpoint_of_present_missing φ hya hb) _ hl
    rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact NearOrbit.endpoint_of_missing_present φ h1 h2
    · exact NearOrbit.endpoint_of_present_missing φ h1 h2
  exact ⟨fun h => hzsep h.symm,fun h => hzsep (hl.trans h.symm)⟩

theorem kempe_missing_fixed_iff {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (a b g : Fin 7) (z v : V)
    (hga : g ≠ a) (hgb : g ≠ b) :
    (φ.kempeSwap a b z).Missing v g ↔ φ.Missing v g := by
  by_cases h : (φ.twoColour a b).Reachable z v
  · rw [φ.missing_kempeSwap a b g z v h,Equiv.swap_apply_of_ne_of_ne hga hgb]
  · exact φ.missing_kempeSwap_of_not_reachable a b g z v h

theorem kempe_colour_fixed_iff {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (a b g : Fin 7) (z : V)
    (hga : g ≠ a) (hgb : g ≠ b) {v u : V} (f : P.Adj v u) :
    (φ.kempeSwap a b z).colour f = g ↔ φ.colour f = g := by
  by_cases h : (φ.twoColour a b).Reachable z v
  · rw [φ.kempeSwap_colour_of_reachable a b f h]
    constructor
    · intro he
      have hs := congrArg (Equiv.swap a b) he
      simpa [Equiv.swap_apply_of_ne_of_ne hga hgb] using hs
    · intro he
      rw [he,Equiv.swap_apply_of_ne_of_ne hga hgb]
  · rw [φ.kempeSwap_colour_of_not_reachable a b f h]

/-- Normalize the second missing colour of a retained remote five
endpoint to the stem colour. Both actual root stars, their palettes,
and every gamma incidence are preserved. -/
theorem normalize_retained_five_arm (hc : SevenCritical G) {x y w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) (hβ : φ.Missing y β)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hfγ : φ.colour f ≠ γ) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      (∀ m, ψ.Missing x m ↔ φ.Missing x m) ∧
      (∀ m, ψ.Missing y m ↔ φ.Missing y m) ∧
      ψ.colour e = φ.colour e ∧ ψ.colour f ≠ γ ∧
      ψ.Missing z γ ∧ ψ.Missing z (φ.colour e) ∧
      (∀ {a b : V} (j : (FanRoot G x y).Adj a b), ψ.colour j = γ ↔ φ.colour j = γ) := by
  classical
  let c := φ.colour e
  have hcβ : c ≠ β := fun h => hβ e h
  have hγβ : γ ≠ β := fun h => hpy (h.symm ▸ hβ)
  have hxc : φ.Missing x c :=
    (root_coverage hc hxy hx hy φ γ hpx hpy c heγ).resolve_right (fun h => h e rfl)
  have hz5 : G.degree z = 5 := by
    by_contra h
    exact hfγ (AuditTight.remote_low_arm_colour hc hxy hx hy (by omega) hxw hxz hyz φ γ hpx hpy e heγ f)
  have hzg : φ.Missing z γ := by
    by_contra hn
    exact hfγ (AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy e heγ f hn)
  by_cases hzc : φ.Missing z c
  · exact ⟨φ,fun _ => Iff.rfl,fun _ => Iff.rfl,rfl,hfγ,hzg,hzc,fun _ => Iff.rfl⟩
  have second (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hxc' : ρ.Missing x c) (hyβ' : ρ.Missing y β)
      (hzb' : ρ.Missing z β) (hzg' : ρ.Missing z γ)
      (hzc' : ¬ ρ.Missing z c) :
      ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
        (∀ m, ψ.Missing x m ↔ ρ.Missing x m) ∧
        (∀ m, ψ.Missing y m ↔ ρ.Missing y m) ∧
        ψ.colour e = ρ.colour e ∧ ψ.Missing z γ ∧ ψ.Missing z c ∧
        (∀ {a b : V} (j : (FanRoot G x y).Adj a b), ψ.colour j = γ ↔ ρ.colour j = γ) := by
    obtain ⟨hX,hY⟩ := root_pair_endpoint_away hc hxy hxz.symm hyz.symm ρ c β hxc' hyβ'
      (.inr ⟨hzc',hzb'⟩)
    let ψ := ρ.kempeSwap c β z
    exact ⟨ψ,fun m => ρ.missing_kempeSwap_of_not_reachable c β m z x hX,
      fun m => ρ.missing_kempeSwap_of_not_reachable c β m z y hY,
      ρ.kempeSwap_colour_of_not_reachable c β e hY,
      (kempe_missing_fixed_iff ρ c β γ z z heγ.symm hγβ).2 hzg',
      (ρ.missing_kempeSwap c β c z z SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_left]; exact hzb'),
      fun j => kempe_colour_fixed_iff ρ c β γ z heγ.symm hγβ j⟩
  by_cases hzb : φ.Missing z β
  · obtain ⟨ψ,hX,hY,he,hg,hc',hG⟩ := second φ hxc hβ hzb hzg hzc
    exact ⟨ψ,hX,hY,he,fun h => hfγ ((hG f).1 h),hg,hc',hG⟩
  let M := (φ.retainedMissing univ z).erase γ
  have hM := φ.degree_add_fanMissing hxy z
  simp only [hz5,hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hM
  have hmγ : γ ∈ φ.retainedMissing univ z := by simp [retainedMissing,hzg]
  have hMc : M.card = 1 := by
    dsimp [M]
    rw [card_erase_of_mem hmγ]
    omega
  obtain ⟨δ,hδ⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨hδγ,hδM⟩ := mem_erase.mp hδ
  have hzδ := (mem_filter.mp hδM).2
  have hδβ : δ ≠ β := fun h => hzb (h ▸ hzδ)
  have hδc : δ ≠ c := fun h => hzc (h ▸ hzδ)
  have hyδ : ¬ φ.Missing y δ := by
    intro h
    have H := φ.degree_add_fanMissing hxy y
    simp only [hy,or_true,ite_true] at H
    have hcard : (φ.retainedMissing univ y).card ≤ 1 := by omega
    exact hδβ (card_le_one.mp hcard δ (by simp [retainedMissing,h]) β (by simp [retainedMissing,hβ]))
  have hxδ := (root_coverage hc hxy hx hy φ γ hpx hpy δ hδγ).resolve_right hyδ
  obtain ⟨hX,hY⟩ := root_pair_endpoint_away hc hxy hxz.symm hyz.symm φ δ β hxδ hβ
    (.inl ⟨hzδ,hzb⟩)
  let ρ := φ.kempeSwap δ β z
  have hX' (m : Fin 7) : ρ.Missing x m ↔ φ.Missing x m :=
    φ.missing_kempeSwap_of_not_reachable δ β m z x hX
  have hY' (m : Fin 7) : ρ.Missing y m ↔ φ.Missing y m :=
    φ.missing_kempeSwap_of_not_reachable δ β m z y hY
  have he' : ρ.colour e = φ.colour e := φ.kempeSwap_colour_of_not_reachable δ β e hY
  have hG' {a b : V} (j : (FanRoot G x y).Adj a b) : ρ.colour j = γ ↔ φ.colour j = γ :=
    kempe_colour_fixed_iff φ δ β γ z hδγ.symm hγβ j
  have hzb' : ρ.Missing z β :=
    (φ.missing_kempeSwap δ β β z z SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_right]; exact hzδ)
  have hzg' := (kempe_missing_fixed_iff φ δ β γ z z hδγ.symm hγβ).2 hzg
  have hzc' : ¬ ρ.Missing z c := fun h =>
    hzc ((kempe_missing_fixed_iff φ δ β c z z hδc.symm hcβ).1 h)
  obtain ⟨ψ,hX'',hY'',he'',hg,hc',hG⟩ := second ρ ((hX' c).2 hxc) ((hY' β).2 hβ) hzb' hzg' hzc'
  exact ⟨ψ,fun m => (hX'' m).trans (hX' m),fun m => (hY'' m).trans (hY' m),
    he''.trans he',fun h => hfγ ((hG' f).1 ((hG f).1 h)),hg,hc',
    fun j => (hG j).trans (hG' j)⟩

end Main7A2.AuditReceiver
#print axioms Main7A2.AuditReceiver.root_pair_endpoint_away
#print axioms Main7A2.AuditReceiver.normalize_retained_five_arm
