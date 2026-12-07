import Main7A2.CollabDoubleTriangleNormal
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z u v : V}

/-- Two protected cross exchanges move a second exterior vacancy
within the other root's palette while restoring the auxiliary vacancy. -/
theorem collab_protected_second_vacancy (hc : SevenCritical G)
    (e : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (ha : φ.Missing x a) (haz : φ.Missing z a)
    (hb : φ.Missing y b) (hcY : φ.Missing y c) (hcz : φ.Missing z c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (univ \ commonPresent φ) ∧ ψ.Missing z a ∧ ψ.Missing z b := by
  classical
  by_cases hbz : φ.Missing z b
  · exact ⟨φ,global_stable_refl φ _,haz,hbz⟩
  let A := univ \ commonPresent φ
  have haA : a ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.1 ha⟩
  have hbA : b ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.2 hb⟩
  have hcA : c ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.2 hcY⟩
  have hca : c ≠ a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a ha (h ▸ hcY)⟩
  have hcb : c ≠ b := fun h => hbz (h ▸ hcz)
  have hba : b ≠ a := fun h => hbz (h.symm ▸ haz)
  obtain ⟨χ,hs,hbz',hstar⟩ := global_cross hc e φ hzx hzy hbA haA (.inr ⟨hb,ha⟩) haz
  have hcz' : χ.Missing z c := by
    intro w l hl
    have h := hstar w l
    have he : Equiv.swap b a (φ.colour l) = c := h.symm.trans hl
    have he' := congrArg (Equiv.swap b a) he
    rw [Equiv.swap_apply_self,Equiv.swap_apply_of_ne_of_ne hcb hca] at he'
    exact hcz l he'
  obtain ⟨ψ,ht,haz',hstar'⟩ := global_cross hc e χ hzx hzy haA hcA
    (.inl ⟨(hs.1 a).2 ha,(hs.2.1 c).2 hcY⟩) hcz'
  have hbz'' : ψ.Missing z b := by
    intro w l hl
    have h := hstar' w l
    have he : Equiv.swap a c (χ.colour l) = b := h.symm.trans hl
    have he' := congrArg (Equiv.swap a c) he
    rw [Equiv.swap_apply_self,Equiv.swap_apply_of_ne_of_ne hba hcb.symm] at he'
    exact hbz' l he'
  exact ⟨ψ,global_stable_trans hs ht,haz',hbz''⟩

/-- Any prescribed quartic-root missing colour can also be made
missing at the remote low vertex, with the full-root vacancy retained. -/
theorem collab_triangle_two_vacancies (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    {a b : Fin 7} (ha : φ.Missing x a) (hb : φ.Missing y b) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (univ \ commonPresent φ) ∧ ψ.Missing z a ∧ ψ.Missing z b := by
  classical
  obtain ⟨χ,hs,haz,hR⟩ := collab_triangle_normalize hc e dx dy hyz hyu hyv dz huv φ f g j g' j' ha
  have haχ := (hs.1 a).2 ha
  have hbχ := (hs.2.1 b).2 hb
  have hzcard := remote_missing_card e f.ne.symm hyz.symm χ
  obtain ⟨c,hcZ,hca⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < (χ.retainedMissing univ z).card by simp; omega)
  have hcz := (mem_filter.mp hcZ).2
  have hxcard := χ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hxcard
  have hcx : ¬ χ.Missing x c := by
    intro h
    have hsub : ({a,c}:Finset (Fin 7)) ⊆ χ.retainedMissing univ x := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_filter.mpr ⟨mem_univ _,haχ⟩
      · have he := mem_singleton.mp hd
        exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩
    have hcard := card_le_card hsub
    rw [card_pair (fun he => hca (by simp [he]))] at hcard
    omega
  have hcY : χ.Missing y c := by
    by_contra hn
    exact r49c_double_triangle_present hc e dx dy hyz hyu hyv dz huv χ f g j g' j'
      c (mem_filter.mpr ⟨mem_univ _,hcx,hn⟩) hcz
  obtain ⟨ψ,ht,haz',hbz'⟩ := collab_protected_second_vacancy hc e f.ne.symm hyz.symm χ haχ haz hbχ hcY hcz
  rw [hR] at ht
  exact ⟨ψ,global_stable_trans hs ht,haz',hbz'⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.collab_protected_second_vacancy
#print axioms Main7A2.AuditSpecial.collab_triangle_two_vacancies
