import Main7A2.CollabDoubleTriangleTwoVacancies

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z u v : V}

/-- Protected normalization of the two noncommon legs to one colour.
All root stars and the entire common palette stay fixed. -/
theorem double_triangle_square_one_orientation (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    {a c d : Fin 7} (ha : φ.Missing x a)
    (hpal : commonPresent φ = {c,d}) (hf : φ.colour f = c)
    (hj' : φ.colour j' = d)
    (hg' : φ.colour g' ∉ commonPresent φ) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (univ \ commonPresent φ) ∧
      ψ.Missing z a ∧ ψ.colour j = ψ.colour g' := by
  classical
  let A := (univ : Finset (Fin 7)) \ commonPresent φ
  let b := φ.colour g'
  have hby : φ.Missing y b := by
    by_contra h
    exact hg' (mem_filter.mpr ⟨mem_univ _,fun hm => hm g' rfl,h⟩)
  have haA : a ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.1 ha⟩
  have hbA : b ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.2 hby⟩
  have hab : a ≠ b := fun h => ha g' h.symm
  obtain ⟨χ,hs,haz,hbz⟩ := collab_triangle_two_vacancies hc e dx dy hyz hyu hyv dz huv
    φ f g j g' j' ha hby
  change GlobalStable φ χ A at hs
  have hcχ : commonPresent χ = commonPresent φ := by
    ext k
    simp only [commonPresent,mem_filter,mem_univ,true_and,hs.1,hs.2.1]
  have hfc : χ.colour f = c := (hs.2.2.1 z f).trans hf
  have hjd : χ.colour j' = d := by
    have hd : φ.colour j' ∉ A := by rw [hj']; simp [A,hpal]
    exact (hs.2.2.2.2.1 v z j' hd).trans hj'
  let p := χ.colour j
  have hpc : p ≠ c := by
    intro h
    exact χ.proper j.symm f.symm g.ne.symm
      ((χ.symmetric j.symm).trans (h.trans (hfc.symm.trans (χ.symmetric f.symm).symm)))
  have hpd : p ≠ d := by
    intro h
    exact χ.proper j.symm j'.symm huv
      ((χ.symmetric j.symm).trans (h.trans (hjd.symm.trans (χ.symmetric j'.symm).symm)))
  have hpR : p ∉ commonPresent χ := by rw [hcχ,hpal]; simp [hpc,hpd]
  have hpa : p ≠ a := fun h => haz j.symm ((χ.symmetric j.symm).trans h)
  have hpb : p ≠ b := fun h => hbz j.symm ((χ.symmetric j.symm).trans h)
  have hpg : χ.colour g' ∉ commonPresent χ := by
    rw [hs.2.2.1 v g',hcχ]
    exact hg'
  have hax := (hs.1 a).2 ha
  have hpy : χ.Missing y p :=
    (collab_triangle_noncommon_legs hc e dx χ g' j hax haz hpg hpR).2
  have hpA : p ∈ A := mem_sdiff.mpr ⟨mem_univ _,by rw [← hcχ]; exact hpR⟩
  obtain ⟨η,ht,hpz,hstar⟩ := global_cross hc e χ f.ne.symm hyz.symm hpA haA
    (.inr ⟨hpy,hax⟩) haz
  have hja : η.colour j = a := by
    rw [← η.symmetric j.symm,hstar u j.symm,χ.symmetric j.symm]
    change Equiv.swap p a p = a
    simp
  have hbz' : η.Missing z b := by
    intro w l hl
    have he := congrArg (Equiv.swap p a) ((hstar w l).symm.trans hl)
    rw [Equiv.swap_apply_self,Equiv.swap_apply_of_ne_of_ne hpb.symm hab.symm] at he
    exact hbz l he
  obtain ⟨ψ,hr,haz',hstar'⟩ := global_cross hc e η f.ne.symm hyz.symm haA hbA
    (.inl ⟨(ht.1 a).2 hax,(ht.2.1 b).2 ((hs.2.1 b).2 hby)⟩) hbz'
  have hjb : ψ.colour j = b := by
    rw [← ψ.symmetric j.symm,hstar' u j.symm,η.symmetric j.symm,hja]
    simp
  have hstable := global_stable_trans hs (global_stable_trans ht hr)
  refine ⟨ψ,hstable,haz',?_⟩
  rw [hstable.2.2.1 v g',hjb]

/-- A real double triangle can be normalized to a genuine alternating
four-cycle, with the unique full-root vacancy also missing at its
remote quartic. This is a reduction, not yet an exclusion. -/
theorem double_triangle_square_normalize (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    {a : Fin 7} (ha : φ.Missing x a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (univ \ commonPresent φ) ∧
      ψ.Missing x a ∧ ψ.Missing z a ∧
      ψ.colour g = ψ.colour j' ∧ ψ.colour j = ψ.colour g' := by
  classical
  obtain ⟨c,d,hcd,hpal,hf,h⟩ := r49c_double_triangle_colours hc e dx dy hyz hyu hyv dz huv
    φ f g j g' j'
  rcases h with h | h
  · obtain ⟨ψ,hs,haz,he⟩ := double_triangle_square_one_orientation hc e dx dy hyz hyu hyv dz huv
      φ f g j g' j' ha hpal hf h.2.1 h.2.2.2
    have hjfix : ψ.colour j' = φ.colour j' := hs.2.2.2.2.1 v z j' (by
      rw [h.2.1]; simp [hpal])
    exact ⟨ψ,hs,(hs.1 a).2 ha,haz,
      (hs.2.2.1 u g).trans (h.1.trans (h.2.1.symm.trans hjfix.symm)),he⟩
  · obtain ⟨ψ,hs,haz,he⟩ := double_triangle_square_one_orientation hc e dx dy hyz hyv hyu dz huv.symm
      φ f g' j' g j ha hpal hf h.2.1 h.2.2.2
    have hjfix : ψ.colour j = φ.colour j := hs.2.2.2.2.1 u z j (by
      rw [h.2.1]; simp [hpal])
    exact ⟨ψ,hs,(hs.1 a).2 ha,haz,he.symm,
      hjfix.trans (h.2.1.trans (h.1.symm.trans (hs.2.2.1 v g').symm))⟩

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.double_triangle_square_one_orientation
#print axioms Main7A2.Lean1R143.double_triangle_square_normalize
