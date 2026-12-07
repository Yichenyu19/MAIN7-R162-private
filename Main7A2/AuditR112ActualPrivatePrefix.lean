import Main7A2.AuditR112NoExitTwo
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t q : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

/-- At a five--six root with two actual common rows and two
private stems, a C-vacancy at z forces a private-terminal prefix
starting in the six-root missing palette. No choice of a
hypothetical colour table is assumed. -/
theorem actual_private_prefix (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w) (htw : ∀ i, t ≠ w i)
    (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c)) :
    ∃ a, φ.Missing s a ∧ PrivatePrefix w f g φ l a := by
  classical
  let A : Fin 2 → Fin 7 := fun i => φ.colour (f i)
  let B : Fin 2 → Fin 7 := fun i => φ.colour (g i)
  let p := φ.colour l
  let d := φ.colour j
  let R := commonPresent φ
  let N := φ.retainedMissing univ s
  let M := φ.retainedMissing univ x
  have h01 : (0:Fin 2) ≠ 1 := by decide
  have ha : A 0 ≠ A 1 := φ.proper (f 0) (f 1) (fun he => h01 (hw he))
  have hb : B 0 ≠ B 1 := φ.proper (g 0) (g 1) (fun he => h01 (hw he))
  have hp (i : Fin 2) : p ≠ A i := φ.proper l (f i) (htw i)
  have hd (i : Fin 2) : d ≠ A i := φ.proper j (f i) (hqw i)
  have hpd : p ≠ d := φ.proper l j htq
  have hab (i : Fin 2) : A i ≠ B i := by
    intro he
    exact φ.proper (f i).symm (g i).symm hzx.symm
      ((φ.symmetric (f i).symm).trans (he.trans (φ.symmetric (g i))))
  have hNc : N.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + N.card = 7+1 at h
    omega
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 7+1 at h
    omega
  obtain ⟨n₀,n₁,hn01,heN⟩ := card_eq_two.mp hNc
  have hN0 : n₀ ∈ N := by rw [heN]; simp
  have hN1 : n₁ ∈ N := by rw [heN]; simp
  have hm0 := (mem_filter.mp hN0).2
  have hm1 := (mem_filter.mp hN1).2
  have hm_present (c : Fin 7) (hm : φ.Missing s c) : ¬ φ.Missing x c :=
    fun hx => hc.no_seven_colour ⟨φ.restoreEdge c hx hm⟩
  let T : Finset (Fin 7) := {A 0,A 1,p,d}
  have hTc : T.card = 4 := by
    simp [T,ha,(hp 0).symm,(hp 1).symm,(hd 0).symm,(hd 1).symm,hpd]
  have hT : T ⊆ (univ : Finset (Fin 7)) \ M := by
    intro c h
    change c ∈ ({A 0,A 1,p,d}:Finset (Fin 7)) at h
    simp only [mem_insert,mem_singleton] at h
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro hm
    have hm' := (mem_filter.mp hm).2
    rcases h with he | he | he | he
    · exact hm' (f 0) he.symm
    · exact hm' (f 1) he.symm
    · exact hm' l he.symm
    · exact hm' j he.symm
  have hcover : T = (univ : Finset (Fin 7)) \ M :=
    eq_of_subset_of_card_le hT (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hMc,hTc])
  have cover (c : Fin 7) (hm : ¬ φ.Missing x c) :
      c = A 0 ∨ c = A 1 ∨ c = p ∨ c = d := by
    have h : c ∈ T := by
      rw [hcover]
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hm (mem_filter.mp h).2⟩
    simpa [T] using h
  have hnR (c : Fin 7) (hm : φ.Missing s c) : c ∉ R :=
    fun h => (mem_filter.mp h).2.2 hm
  have hrcover (c : Fin 7) (h : c ∈ R) : c = A 0 ∨ c = A 1 ∨ c = p ∨ c = d :=
    cover c (mem_filter.mp h).2.1
  have start (i : Fin 2) (h : n₀ = A i ∨ n₁ = A i) : A i ∉ R := by
    rcases h with h | h
    · exact hnR _ (h ▸ hm0)
    · exact hnR _ (h ▸ hm1)
  have step (i : Fin 2) (h : n₀ = A i ∨ n₁ = A i) : B i ∈ R := by
    by_contra hh
    exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i i (start i h) hh (.inl rfl)
  have step2 (i k : Fin 2) (h : n₀ = A i ∨ n₁ = A i) (he : B i = A k) : B k ∈ R := by
    by_contra hh
    exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i k (start i h) hh
      (.inr ⟨step i h,he⟩)
  have reach := two_prefix_target (A 0) (A 1) (B 0) (B 1) p d n₀ n₁ (fun c => c ∈ R)
    ha hb (hp 0) (hp 1) (hd 0) (hd 1) hpd (hab 0) (hab 1)
    hn01 (hnR _ hm0) (hnR _ hm1)
    (cover _ (hm_present _ hm0)) (cover _ (hm_present _ hm1))
    (hrcover _) (hrcover _) (step 0) (step 1) (step2 0 1) (step2 1 0)
  have bridge {a : Fin 7} (h : TwoPrefix (A 0) (A 1) (B 0) (B 1) a p) :
      PrivatePrefix w f g φ l a := by
    rcases h with h | h | h | h | h
    · exact .inl h.symm
    · exact .inr (.inl ⟨0,h.1.symm,h.2⟩)
    · exact .inr (.inl ⟨1,h.1.symm,h.2⟩)
    · exact .inr (.inr ⟨0,1,h01,h.1.symm,h.2.1,h.2.2⟩)
    · exact .inr (.inr ⟨1,0,h01.symm,h.1.symm,h.2.1,h.2.2⟩)
  exact reach.elim (fun h => ⟨n₀,hm0,bridge h⟩) (fun h => ⟨n₁,hm1,bridge h⟩)

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.actual_private_prefix
