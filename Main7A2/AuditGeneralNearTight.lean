import Main7A2.AuditGeneralPalette

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem retained_le {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (K : Finset (Fin k)) :
    φ.rootedRetention K ≤ G := by
  intro a b h
  have h' : (φ.rootedRetention univ).Adj a b := by
    rcases h with ⟨ed,_⟩ | hr
    · exact .inl ⟨ed,mem_univ _⟩
    · exact .inr hr
  exact (φ.rootedRetention_univ e) ▸ h'

theorem near_common_unique (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y) (ht : G.degree x + G.degree y = k+3)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    ∃ γ : Fin k, commonPresent φ = {γ} := by
  classical
  have h := commonPresent_card hG e φ
  exact card_eq_one.mp (by omega : (commonPresent φ).card = 1)

theorem near_tight_kernel (hG : ¬ HasKColouring G k)
    {x y : V} (e : G.Adj x y) (ht : G.degree x + G.degree y = k+3)
    (hx : G.degree x ≤ k) (hy : G.degree y ≤ k)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (γ : Fin k)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    let H := φ.rootedRetention (univ.erase γ)
    ∃ F ≤ H, EdgeMinimalObstruction F (k-1) ∧ F.Adj x y ∧
      F.degree x + 1 = G.degree x ∧ F.degree y + 1 = G.degree y ∧
      (∀ v, H.degree v ≤ k-1) ∧
      (∀ v, H.Adj y v → F.Adj y v) ∧
      (∀ v, H.Adj y v → v ≠ x → F.degree v = k-1) := by
  classical
  dsimp only
  obtain ⟨c,hc⟩ := near_common_unique hG e ht φ
  have hγ : γ ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hpx,hpy⟩
  have he : commonPresent φ = {γ} := by
    rw [hc,mem_singleton] at hγ
    rw [hc,hγ]
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hk : K.card = k-1 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,he,card_singleton]
  have hpos : 0 < k := by omega
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    common_palette_tight_kernel hG e φ hx hy
  change EdgeMinimalObstruction F K.card at hF
  change F.degree x = H.degree x at ex
  change F.degree y = H.degree y at ey
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  have hdx := φ.degree_rootedRetention_add_missing K e x
  have hdy := φ.degree_rootedRetention_add_missing K e y
  rw [common_palette_retained_missing φ x (.inl rfl)] at hdx
  rw [common_palette_retained_missing φ y (.inr rfl)] at hdy
  simp only [true_or,or_true,ite_true] at ha hb hdx hdy
  change H.degree x + (φ.retainedMissing univ x).card = K.card + 1 at hdx
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdy
  have hK : K = univ.erase γ := by ext a; simp [K,he]
  have h1 : F.degree x + 1 = G.degree x := by omega
  have h2 : F.degree y + 1 = G.degree y := by omega
  refine ⟨F,?_,hk ▸ hF,hroot,h1,h2,?_,?_,?_⟩
  · simpa only [← hK] using hFH
  · intro v
    rw [← hK,← hk]
    exact hcap v
  · intro v ev
    rw [← hK] at ev
    exact sy v ev
  · intro v ev hn
    rw [← hK] at ev
    exact hk ▸ fy v ev hn

theorem near_tight_low_arm (hG : ¬ HasKColouring G k)
    {x y w z : V} (e : G.Adj x y)
    (ht : G.degree x + G.degree y = k+3)
    (hx : G.degree x ≤ k) (hy : G.degree y < k)
    (hz : G.degree z + 2 ≤ k)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (γ : Fin k)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ γ) : φ.colour g = γ := by
  classical
  by_contra hg
  let K := (univ : Finset (Fin k)).erase γ
  let H := φ.rootedRetention K
  have hfw : H.Adj y w := .inl ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩⟩
  have hgz : H.Adj w z := .inl ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    near_tight_kernel hG e ht hx (by omega) φ γ hpx hpy
  have hwF := fy w hfw hxw.symm
  have hwH : H.degree w = k-1 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hh := hcap w
    change H.degree w ≤ k-1 at hh
    omega
  have gF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgz
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hzF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega) (by omega) hxw hxz hyz (sy w hfw) gF.symm ψ
  have hsub : F ≤ G := hFH.trans (retained_le e φ K)
  have hle := SimpleGraph.degree_le_of_le hsub (v := z)
  omega

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.retained_le
#print axioms Main7A2.AuditGeneralPalette.near_common_unique
#print axioms Main7A2.AuditGeneralPalette.near_tight_kernel
#print axioms Main7A2.AuditGeneralPalette.near_tight_low_arm
