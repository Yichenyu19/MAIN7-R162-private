import Main7A2.AuditR115PatternRestoration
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

theorem detached_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    {a r : Fin 7} (ha' : φ.Missing s a) (haz : φ.Missing z a)
    (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r) (hrz : φ.Missing z r)
    (hpre : PrivatePrefix w f g φ l a)
    (hheads : ∀ i, ¬ φ.Missing s (φ.colour (g i))) : False := by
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

  have to_two (k : V) (l' : (FanRoot G x s).Adj x k) (b : Fin 7)
      (h : PrivatePrefix w f g φ l' b) : TwoPrefix (A 0) (A 1) (B 0) (B 1) b (φ.colour l') := by
    rcases h with h | h | h
    · exact .inl h.symm
    · obtain ⟨i,hi,hj⟩ := h
      fin_cases i
      · exact .inr (.inl ⟨hi.symm,hj⟩)
      · exact .inr (.inr (.inl ⟨hi.symm,hj⟩))
    · obtain ⟨i,j,hij,hi,hijc,hj⟩ := h
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact .inr (.inr (.inr (.inl ⟨hi.symm,hijc,hj⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hi.symm,hijc,hj⟩)))
      · exact False.elim (hij rfl)
  obtain ⟨b,hbs,hpb⟩ := actual_private_prefix w f g hc e dx ds hzx hzs hn hw hqw htw htq.symm φ j l
    ⟨a,haz,.inr ha'⟩
  have hpatterns := detached_patterns (A 0) (A 1) (B 0) (B 1) p d r a b
    (fun c => φ.Missing s c) ha hb (hp 0) (hp 1) (hd 0) (hd 1) hpd (hab 0) (hab 1)
    ha' hbs (mem_filter.mp hr).2.2 (hheads 0) (hheads 1) (fun he => hrz (g 0) he.symm)
    (fun he => hrz (g 1) he.symm) (cover r (mem_filter.mp hr).2.1)
    (to_two t l a hpre) (to_two q j b hpb)
  have exit (c : Fin 7) (h : ExitLabel (A 0) (A 1) p d c) : φ.Missing x c := by
    by_contra hm
    rcases cover c hm with he | he | he | he
    · exact h.1 he
    · exact h.2.1 he
    · exact h.2.2.1 he
    · exact h.2.2.2 he
  rcases hpatterns with ⟨hri,hc'⟩ | ⟨hri,hc'⟩
  · apply detached_pattern_restore w f g hc e hzx hzs hn htx htz hts hpriv hw htw φ l
      ha' haz hrt hrz 0 1 h01 hri.symm
    rcases hc' with ⟨he,hb'⟩ | ⟨he,hl,hb'⟩ | ⟨he,hl,hb'⟩
    · exact .inl ⟨he.symm,exit _ hb'⟩
    · exact .inr (.inl ⟨he.symm,hl,exit _ hb'⟩)
    · exact .inr (.inr ⟨he.symm,hl,exit _ hb'⟩)
  · apply detached_pattern_restore w f g hc e hzx hzs hn htx htz hts hpriv hw htw φ l
      ha' haz hrt hrz 1 0 h01.symm hri.symm
    rcases hc' with ⟨he,hb'⟩ | ⟨he,hl,hb'⟩ | ⟨he,hl,hb'⟩
    · exact .inl ⟨he.symm,exit _ hb'⟩
    · exact .inr (.inl ⟨he.symm,hl,exit _ hb'⟩)
    · exact .inr (.inr ⟨he.symm,hl,exit _ hb'⟩)

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.detached_impossible
