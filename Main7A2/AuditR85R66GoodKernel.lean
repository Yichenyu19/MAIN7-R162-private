import Main7A2.AuditR85R66SharedSixJointBound
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The good physical neighbours at a nonfull root of a six-kernel. -/
def GoodSixSlots (F : SimpleGraph V) [DecidableRel F.Adj] (s x : V) : Finset V :=
  (F.neighborFinset s).filter (fun w => w ≠ x ∧ F.degree w = 6 ∧
    ∀ z, z ≠ s → z ≠ x → F.Adj w z → 5 ≤ F.degree z)

/-- Precisely the six-colour, 5--4 instance of CLMZ Lemma 2.11.
This is an explicit proof obligation, not a declared axiom. -/
def NearGoodSix (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (F : SimpleGraph V) [DecidableRel F.Adj], EdgeMinimalObstruction F 6 →
    (∀ v, F.degree v ≤ 6) → ∀ s x, F.Adj s x →
      F.degree s = 5 → F.degree x = 4 → 3 ≤ (GoodSixSlots F s x).card

/-- In the tight alternative the required three good slots
follow from existing machine-checked path theorems. -/
theorem r85_tight_good_six {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : EdgeMinimalObstruction F 6) (hcap : ∀ v, F.degree v ≤ 6)
    {s x : V} (e : F.Adj s x) (ht : F.degree s + F.degree x = 8)
    (hslo : 4 ≤ F.degree s) (hshi : F.degree s < 6) :
    3 ≤ (GoodSixSlots F s x).card := by
  classical
  obtain ⟨φ⟩ := hF.colour_delete_edge e.symm
  have hsub : (F.neighborFinset s).erase x ⊆ GoodSixSlots F s x := by
    intro w hw
    obtain ⟨hwx,hwN⟩ := mem_erase.mp hw
    have ew := (F.mem_neighborFinset s w).1 hwN
    have hwF := AuditTight.tight_other_full hF hcap e (by omega) ew hwx
    refine mem_filter.mpr ⟨hwN,hwx,hwF,?_⟩
    intro z hzs hzx ez
    have h := tight_path_full_of_second_nonfull hF.uncolourable e.symm
      (by omega) hshi hwx.symm hzx.symm hzs.symm ew ez.symm φ
    omega
  have h := card_le_card hsub
  rw [card_erase_of_mem ((F.mem_neighborFinset s x).2 e),SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Single deletion at 6--5 root: the tight case is fully proved,
and the only additional local input is NearGoodSix. -/
theorem r85_single_good_kernel (hc : SevenCritical G) (hnear : NearGoodSix V)
    {s x : V} (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7) (hc' : c ∈ commonPresent φ) :
    let H := φ.rootedRetention (univ.erase c)
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj s x ∧
      (∀ v, H.degree v ≤ 6) ∧ 3 ≤ (GoodSixSlots F s x).card := by
  classical
  dsimp only
  obtain ⟨F,hFH,hF,hroot,hsl,hsh,hxl,hxh,hsum,hcap,_⟩ :=
    five_six_single_kernel_capacity hc e hs hx φ c hc'
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  refine ⟨F,hFH,hF,hroot,hcap,?_⟩
  by_cases h : F.degree s + F.degree x = 8
  · exact r85_tight_good_six hF hfmax hroot h hsl (by omega)
  · exact hnear F hF hfmax s x hroot (by omega) (by omega)

/-- Exact retained host degrees when the deleted colour is
actually presented at a specified vertex. -/
theorem r85_present_retention_degree {s x v : V} (e : G.Adj s x)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7)
    (hc : ¬ φ.Missing v c) :
    (φ.rootedRetention (univ.erase c)).degree v + 1 = G.degree v := by
  classical
  let K := (univ : Finset (Fin 7)).erase c
  have hk : K.card = 6 := by simp [K]
  have hm : φ.retainedMissing K v = φ.retainedMissing univ v := by
    ext d
    simp only [retainedMissing,mem_filter,K,mem_erase,mem_univ,and_true,true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun he => hc (he ▸ h),h⟩
  have h₁ := φ.degree_rootedRetention_add_missing K e v
  have h₂ := φ.degree_add_fanMissing e v
  rw [hm] at h₁
  change (φ.rootedRetention K).degree v + _ = _ at h₁
  rw [hk] at h₁
  change (φ.rootedRetention K).degree v + 1 = G.degree v
  by_cases hv : v = s ∨ v = x <;> simp [hv] at h₁ h₂ <;> omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r85_tight_good_six
#print axioms Main7A2.AuditSpecial.r85_single_good_kernel
#print axioms Main7A2.AuditSpecial.r85_present_retention_degree
