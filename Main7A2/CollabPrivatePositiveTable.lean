import Main7A2.AuditR78R66SharedSixTable
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
open PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V}

/-- If the exterior owner has no covered vacancy in ANY root table,
the three missing sets give a universal elementary cover. -/
theorem private_zero_cover (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dz : G.degree z = 5)
    (hzx : z ≠ x) (hzs : z ≠ s)
    (hzero : ∀ (φ : ProperEdgeColouring (FanRoot G x s) 7) c,
      φ.Missing z c → ¬ (φ.Missing x c ∨ φ.Missing s c)) :
    ElementaryCover (FanRoot G x s) ({x,s,z}:Finset V) := by
  classical
  intro φ c
  let Z := φ.retainedMissing univ z
  have hZ : Z.card = 2 := by rw [remote_missing_card e hzx hzs φ,dz]
  have hR := commonPresent_card hc e φ
  rw [dx,ds] at hR
  have hsub : Z ⊆ commonPresent φ := by
    intro b hb
    have h := hzero φ b (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,fun hm => h (.inl hm),fun hm => h (.inr hm)⟩
  have heq : Z = commonPresent φ := eq_of_subset_of_card_le hsub (by omega)
  have hx : φ.Missing x c → ¬ φ.Missing s c := fun a b =>
    hc.no_seven_colour ⟨φ.restoreEdge c a b⟩
  have hz : φ.Missing z c → ¬ (φ.Missing x c ∨ φ.Missing s c) := hzero φ c
  have hpair (v w : V) (hv : v ∈ ({x,s,z}:Finset V)) (hw : w ∈ ({x,s,z}:Finset V))
      (hm : φ.Missing v c) (hn : φ.Missing w c) : v = w := by
    simp only [mem_insert,mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · rfl
    · exact False.elim (hx hm hn)
    · exact False.elim (hz hn (.inl hm))
    · exact False.elim (hx hn hm)
    · rfl
    · exact False.elim (hz hn (.inr hm))
    · exact False.elim (hz hm (.inl hn))
    · exact False.elim (hz hm (.inr hn))
    · rfl
  by_cases hxc : φ.Missing x c
  · exact ⟨x,⟨by simp,hxc⟩,fun v hv => hpair v x hv.1 (by simp) hv.2 hxc⟩
  by_cases hsc : φ.Missing s c
  · exact ⟨s,⟨by simp,hsc⟩,fun v hv => hpair v s hv.1 (by simp) hv.2 hsc⟩
  have hRmem : c ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hxc,hsc⟩
  have hzC : c ∈ Z := heq.symm ▸ hRmem
  have hzc := (mem_filter.mp hzC).2
  exact ⟨z,⟨by simp,hzc⟩,fun v hv => hpair v z hv.1 (by simp) hv.2 hzc⟩

/-- The private six-root problem always admits a genuine table with
a covered vacancy at the exterior five-owner. No prefix or terminal
restoration hypotheses are needed for this entrance. -/
theorem private_positive_table (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dz : G.degree z = 5)
    (hzx : z ≠ x) (hzs : z ≠ s)
    (et : G.Adj x t) (dt : G.degree t = 6) (hts : t ≠ s) :
    ∃ φ : ProperEdgeColouring (FanRoot G x s) 7,
      ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c) := by
  classical
  by_contra hn
  have hcover := private_zero_cover hc e dx ds dz hzx hzs
    (fun φ c hz hC => hn ⟨φ,c,hz,hC⟩)
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  let D : Finset V := {x,s,z}
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ x
  let T : BoundaryTable (FanRoot G x s) D x A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have htx : t ≠ x := et.ne.symm
  have htz : t ≠ z := by intro h; rw [h,dz] at dt; omega
  have htD : t ∉ D := by simp [D,htx,hts,htz]
  have l : (FanRoot G x s).Adj x t :=
    (fanRoot_adj_of_ne et.symm htx hts).symm
  have hcount := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hcount
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hbA : b ∉ A := by simp [A,hb]
  have htm := remote_missing_card e htx hts φ
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by omega)
  exact adjacent_no_missing T hcover (by simp [D]) htD l b hbA m (mem_filter.mp hm).2

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.private_zero_cover
#print axioms Main7A2.AuditSpecial.ProtectedRouting.private_positive_table
