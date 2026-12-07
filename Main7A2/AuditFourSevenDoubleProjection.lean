import Main7A2.AuditFourSixProjection
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem four_seven_double_kernel (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    let H := φ.rootedRetention (univ \ commonPresent φ)
    ∃ F ≤ H, EdgeMinimalObstruction F 5 ∧ F.Adj x y ∧
      F.degree x = 5 ∧ F.degree y = 2 ∧ (∀ v, H.degree v ≤ 5) ∧
      (∀ v, H.Adj y v → F.Adj y v) ∧
      (∀ v, H.Adj y v → v ≠ x → F.degree v = 5) := by
  classical
  dsimp only
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hc' := commonPresent_card hc e φ
  have hk : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    common_palette_tight_kernel hc e φ (by omega) (by omega)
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
  exact ⟨F,hFH,hk ▸ hF,hroot,by omega,by omega,
    fun v => hk ▸ hcap v,sy,fun v h hn => hk ▸ fy v h hn⟩

/-- The retained two-edge arm is full in the actual five-colour
kernel, so its endpoint cannot have original degree at most four. -/
theorem four_seven_double_arm_full (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ) :
    let H := φ.rootedRetention (univ \ commonPresent φ)
    H.degree z = 5 := by
  classical
  dsimp only
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hfw : H.Adj y w := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hf⟩⟩
  have hgz : H.Adj w z := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,hg⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    four_seven_double_kernel hc e hx hy φ
  have hwF := fy w hfw hxw.symm
  have hwH : H.degree w = 5 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hh := hcap w
    change H.degree w ≤ 5 at hh
    omega
  have gF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgz
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hzF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega) (by omega) hxw hxz hyz (sy w hfw) gF.symm ψ
  have hle : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  have hh := hcap z
  change H.degree z ≤ 5 at hh
  change H.degree z = 5
  omega

theorem four_seven_strong_arm_common (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) :
    φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hg
  have h := four_seven_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
  have hle := SimpleGraph.degree_le_of_le
    (common_retained_le e φ (univ \ commonPresent φ)) (v := z)
  omega

theorem four_seven_five_arm_missing_common (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ) :
    ∀ c ∈ commonPresent φ, φ.Missing z c := by
  classical
  intro c hc' u ed he
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have h := four_seven_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
  have hHG := common_retained_le e φ K
  have heq : H.degree z = G.degree z := by rw [hz]; exact h
  have hret : H.Adj z u := AuditTight.star_of_degree_eq hHG heq
    (fanRoot_adj_iff.mp ed).1
  rcases hret with ⟨ed',hm⟩ | hroot
  · exact (mem_sdiff.mp hm).2 (he.symm ▸ hc')
  · rw [SimpleGraph.edge_adj] at hroot
    rcases hroot.1 with h' | h'
    · exact hxz h'.1.symm
    · exact hyz h'.1.symm


/-- A retained arm in a genuine 7--4 root cannot terminate
at a vertex with an outside vacancy. -/
theorem four_seven_retained_arm_missing_subset (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin 7} (hp : φ.Missing z p) : p ∈ commonPresent φ := by
  classical
  by_contra hn
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have h := four_seven_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
  change H.degree z = 5 at h
  have hR := commonPresent_card hc e φ
  have hk : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hcount := φ.degree_rootedRetention_add_missing K e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  change H.degree z + (φ.retainedMissing K z).card = K.card at hcount
  have hm : p ∈ φ.retainedMissing K z :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hp⟩
  have hp' := card_pos.mpr (show (φ.retainedMissing K z).Nonempty from ⟨p,hm⟩)
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.four_seven_double_kernel
#print axioms Main7A2.AuditSpecial.four_seven_double_arm_full
#print axioms Main7A2.AuditSpecial.four_seven_strong_arm_common
#print axioms Main7A2.AuditSpecial.four_seven_five_arm_missing_common
#print axioms Main7A2.AuditSpecial.four_seven_retained_arm_missing_subset
