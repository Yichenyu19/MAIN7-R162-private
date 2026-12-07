import Main7A2.AuditRetainedPaletteKernel

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual common-present palette of the two roots. -/
def commonPresent {x y : V} (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    Finset (Fin 7) := univ.filter (fun c => ¬ φ.Missing x c ∧ ¬ φ.Missing y c)

theorem commonPresent_card (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    (commonPresent φ).card + 9 = G.degree x + G.degree y := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  simp only [true_or,ite_true,or_true] at ha hb
  change G.degree x + A.card = 8 at ha
  change G.degree y + B.card = 8 at hb
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro m hm hn
    exact hc.no_seven_colour ⟨φ.restoreEdge m
      (by simpa [A,retainedMissing] using hm)
      (by simpa [B,retainedMissing] using hn)⟩
  have he : commonPresent φ = univ \ (A ∪ B) := by
    ext m
    simp [commonPresent,A,B,retainedMissing,not_or]
  rw [he,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hd,card_univ,Fintype.card_fin]
  have hcap := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd,Fintype.card_fin] at hcap
  omega

theorem common_palette_retained_missing {x y : V}
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (v : V)
    (hv : v = x ∨ v = y) :
    φ.retainedMissing (univ \ commonPresent φ) v = φ.retainedMissing univ v := by
  classical
  ext c
  rcases hv with rfl | rfl <;> simp [retainedMissing,commonPresent] <;> tauto

/-- All common-present colours can be deleted at once. The
actual residual root is tight, not merely a colourable host. -/
theorem common_palette_tight_kernel (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hx : G.degree x ≤ 7) (hy : G.degree y ≤ 7) :
    let K := univ \ commonPresent φ
    let H := φ.rootedRetention K
    ∃ F ≤ H, EdgeMinimalObstruction F K.card ∧ F.Adj x y ∧
      F.degree x + F.degree y = K.card + 2 ∧
      F.degree x = H.degree x ∧ F.degree y = H.degree y ∧
      (∀ v, H.degree v ≤ K.card) ∧
      (∀ v, H.Adj y v → F.Adj y v) ∧
      (∀ v, H.Adj y v → v ≠ x → F.degree v = K.card) := by
  classical
  dsimp only
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hk : K.card + (commonPresent φ).card = 7 := by
    dsimp [K]
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have hC := commonPresent_card hc e φ
  have hdx := φ.degree_rootedRetention_add_missing K e x
  have hdy := φ.degree_rootedRetention_add_missing K e y
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  rw [common_palette_retained_missing φ x (.inl rfl)] at hdx
  rw [common_palette_retained_missing φ y (.inr rfl)] at hdy
  simp only [true_or,or_true,ite_true] at ha hb hdx hdy
  change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at hdx
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdy
  have hcap : ∀ v, H.degree v ≤ K.card := by
    intro v
    have h := φ.degree_rootedRetention_add_missing K e v
    change H.degree v + (φ.retainedMissing K v).card = _ at h
    by_cases hvx : v = x
    · subst v; omega
    by_cases hvy : v = y
    · subst v; omega
    simp only [hvx,hvy,or_self,ite_false,Nat.add_zero] at h
    omega
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_edgeMinimalObstruction
    (retained_root_uncolourable hc e φ K) (retained_root_deleted_colourable φ K)
  have he : H.degree x + H.degree y = K.card + 2 := by omega
  obtain ⟨ex,ey,sx,sy⟩ := AuditTight.tight_host_stars hFH hF hcap hroot he
  change F.degree x = H.degree x at ex
  change F.degree y = H.degree y at ey
  have hsum : F.degree x + F.degree y = K.card + 2 := by omega
  have hfmax (v : V) : F.degree v ≤ K.card :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  exact ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,
    fun v ev hn => AuditTight.tight_other_full hF hfmax hroot.symm (by omega) (sy v ev) hn⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.commonPresent_card
#print axioms Main7A2.AuditSpecial.common_palette_retained_missing
#print axioms Main7A2.AuditSpecial.common_palette_tight_kernel
