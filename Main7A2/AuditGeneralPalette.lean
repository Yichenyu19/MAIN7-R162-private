import Main7A2.AuditFiveSixSingleCapacity
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
/-- The retained root host is uncolourable in its own palette size:
a colouring could otherwise be combined with the discarded original
colours, on the same physical graph. -/
theorem retained_root_uncolourable (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (K : Finset (Fin k)) :
    ¬ HasKColouring (φ.rootedRetention K) K.card := by
  classical
  rintro ⟨ψ⟩
  let H := φ.rootedRetention K
  let p : Fin K.card ≃ {c : Fin k // c ∈ K} :=
    (Fintype.equivOfCardEq (by simp : Fintype.card {c : Fin k // c ∈ K} =
      Fintype.card (Fin K.card))).symm
  have outside {a b : V} (f : G.Adj a b) (h : ¬ H.Adj a b) :
      ∃ ed : (FanRoot G x y).Adj a b, φ.colour ed ∉ K := by
    have h' : (φ.rootedRetention univ).Adj a b := (φ.rootedRetention_univ e).symm ▸ f
    rcases h' with ⟨ed,_⟩ | hr
    · exact ⟨ed,fun hm => h (.inl ⟨ed,hm⟩)⟩
    · exact (h (.inr hr)).elim
  let col : EdgeColour G k := fun {a b} f =>
    if h : H.Adj a b then (p (ψ.colour h)).val
    else φ.colour (outside f h).choose
  apply hG
  refine ⟨{colour := col, symmetric := ?_, proper := ?_}⟩
  · intro a b f
    by_cases h : H.Adj a b
    · simpa [col,h,h.symm] using congrArg (fun i => (p i).val) (ψ.symmetric h)
    · have hn : ¬ H.Adj b a := fun hh => h hh.symm
      simpa [col,h,hn] using φ.symmetric (outside f h).choose
  · intro a b d f g hne
    by_cases hf : H.Adj a b <;> by_cases hg : H.Adj a d
    · simp only [col,dif_pos hf,dif_pos hg]
      intro h
      exact ψ.proper hf hg hne (p.injective (Subtype.ext h))
    · simp only [col,dif_pos hf,dif_neg hg]
      intro h
      exact (outside g hg).choose_spec (h ▸ (p (ψ.colour hf)).property)
    · simp only [col,dif_neg hf,dif_pos hg]
      intro h
      exact (outside f hf).choose_spec (h.symm ▸ (p (ψ.colour hg)).property)
    · simpa only [col,dif_neg hf,dif_neg hg] using
        φ.proper (outside f hf).choose (outside g hg).choose hne

/-- The same retained host with its real root removed is colourable
with exactly the retained palette size. -/
theorem retained_root_deleted_colourable
    {x y : V} (φ : ProperEdgeColouring (FanRoot G x y) k)
    (K : Finset (Fin k)) :
    HasKColouring (FanRoot (φ.rootedRetention K) x y) K.card := by
  classical
  let p : {c : Fin k // c ∈ K} ≃ Fin K.card :=
    Fintype.equivOfCardEq (by simp)
  have hret {a b : V} (h : (FanRoot (φ.rootedRetention K) x y).Adj a b) :
      (φ.retainedGraph K).Adj a b := by
    rcases (SimpleGraph.deleteEdges_adj.mp h).1 with hr | hr
    · exact hr
    · rw [SimpleGraph.adj_edge] at hr
      have he := hr.1
      exact ((SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr he.symm)).elim
  let col : EdgeColour (FanRoot (φ.rootedRetention K) x y) K.card :=
    fun {_ _} h => p ⟨φ.colour (hret h).choose,(hret h).choose_spec⟩
  refine ⟨{colour := col, symmetric := ?_, proper := ?_}⟩
  · intro a b h
    apply congrArg p
    apply Subtype.ext
    exact φ.symmetric (hret h).choose
  · intro a b d h j hne eq
    exact φ.proper (hret h).choose (hret j).choose hne
      (congrArg Subtype.val (p.injective eq))


/-- Actual common-present palette of the two roots. -/
def commonPresent {x y : V} (φ : ProperEdgeColouring (FanRoot G x y) k) :
    Finset (Fin k) := univ.filter (fun c => ¬ φ.Missing x c ∧ ¬ φ.Missing y c)

theorem commonPresent_card (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    (commonPresent φ).card + (k+2) = G.degree x + G.degree y := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  simp only [true_or,ite_true,or_true] at ha hb
  change G.degree x + A.card = k+1 at ha
  change G.degree y + B.card = k+1 at hb
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro m hm hn
    exact hG ⟨φ.restoreEdge m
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
    (φ : ProperEdgeColouring (FanRoot G x y) k) (v : V)
    (hv : v = x ∨ v = y) :
    φ.retainedMissing (univ \ commonPresent φ) v = φ.retainedMissing univ v := by
  classical
  ext c
  rcases hv with rfl | rfl <;> simp [retainedMissing,commonPresent] <;> tauto

/-- All common-present colours can be deleted at once. The
actual residual root is tight, not merely a colourable host. -/
theorem common_palette_tight_kernel (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hx : G.degree x ≤ k) (hy : G.degree y ≤ k) :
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
  have hk : K.card + (commonPresent φ).card = k := by
    dsimp [K]
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have hC := commonPresent_card hG e φ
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
    (retained_root_uncolourable hG e φ K) (retained_root_deleted_colourable φ K)
  have he : H.degree x + H.degree y = K.card + 2 := by omega
  obtain ⟨ex,ey,sx,sy⟩ := AuditTight.tight_host_stars hFH hF hcap hroot he
  change F.degree x = H.degree x at ex
  change F.degree y = H.degree y at ey
  have hsum : F.degree x + F.degree y = K.card + 2 := by omega
  have hfmax (v : V) : F.degree v ≤ K.card :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  exact ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,
    fun v ev hn => AuditTight.tight_other_full hF hfmax hroot.symm (by omega) (sy v ev) hn⟩


end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.retained_root_uncolourable
#print axioms Main7A2.AuditGeneralPalette.retained_root_deleted_colourable
#print axioms Main7A2.AuditGeneralPalette.commonPresent_card
#print axioms Main7A2.AuditGeneralPalette.common_palette_retained_missing
#print axioms Main7A2.AuditGeneralPalette.common_palette_tight_kernel
