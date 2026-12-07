import Main7A2.TightRootPalette

open Main7 Finset
namespace Main7A2.TightPalette
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {A : Finset (Fin k)}

/-- If the root's second missing palette has two distinct colours,
the stem colour cannot be missing at a remote endpoint. Four complete
cross exchanges suffice; all keep the same actual root table palettes. -/
theorem stem_not_missing (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    {w z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w)
    {b₁ b₂ : Fin k} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ¬ T.col.Missing z (T.col.colour e) := by
  classical
  intro hm
  let c := T.col.colour e
  let g := T.col.colour f
  have hc : c ∈ A := stem_mem T e
  have hgc : g ≠ c := hm f
  have hg : g ∈ A := by
    by_contra hn
    exact two_edge_obstruction T hG hxy hxz hyz e f rfl rfl hc hn hm
  have hcb₁ : c ≠ b₁ := fun h => hb₁ (h ▸ hc)
  have hcb₂ : c ≠ b₂ := fun h => hb₂ (h ▸ hc)
  have hgb₁ : g ≠ b₁ := fun h => hb₁ (h ▸ hg)
  have hgb₂ : g ≠ b₂ := fun h => hb₂ (h ▸ hg)
  have allB (b : Fin k) (hb : b ∉ A) : ¬ T.col.Missing z b := by
    intro h
    obtain ⟨U,hy,hmU,hzU⟩ := swap_away T hG hxy hxz.symm hyz.symm hg hb
      (.inr ⟨fun h => h f rfl,h⟩)
    have hfU : U.col.colour f = b := by rw [hzU w f]; exact Equiv.swap_apply_left g b
    have hmc : U.col.Missing z c := (hmU c).2 (by
      rw [Equiv.swap_apply_of_ne_of_ne hgc.symm (show c ≠ b from fun e => hb (e ▸ hc))]
      exact hm)
    exact two_edge_obstruction U hG hxy hxz hyz e f (hy w e) hfU hc hb hmc
  have hp₁ := allB b₁ hb₁
  have hp₂ := allB b₂ hb₂
  obtain ⟨U1,hy1,hm1,hz1⟩ := swap_away T hG hxy hxz.symm hyz.symm hc hb₁
    (.inl ⟨hm,hp₁⟩)
  have hf1 : U1.col.colour f = g := by
    rw [hz1 w f]
    exact Equiv.swap_apply_of_ne_of_ne hgc hgb₁
  have hmB1 : U1.col.Missing z b₁ := (hm1 b₁).2 (by rw [Equiv.swap_apply_right]; exact hm)
  have hc1 : ¬ U1.col.Missing z c := by
    intro h
    have hh := (hm1 c).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hp₁ hh
  have hp21 : ¬ U1.col.Missing z b₂ := by
    intro h
    have hh := (hm1 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hcb₂.symm hbne.symm] at hh
    exact hp₂ hh
  obtain ⟨U2,hy2,hm2,hz2⟩ := swap_away U1 hG hxy hxz.symm hyz.symm hg hb₁
    (.inr ⟨fun h => h f hf1,hmB1⟩)
  have hf2 : U2.col.colour f = b₁ := by rw [hz2 w f,hf1,Equiv.swap_apply_left]
  have hmg2 : U2.col.Missing z g := (hm2 g).2 (by rw [Equiv.swap_apply_left]; exact hmB1)
  have hc2 : ¬ U2.col.Missing z c := by
    intro h
    have hh := (hm2 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₁] at hh
    exact hc1 hh
  have hp22 : ¬ U2.col.Missing z b₂ := by
    intro h
    have hh := (hm2 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgb₂.symm hbne.symm] at hh
    exact hp21 hh
  obtain ⟨U3,hy3,hm3,hz3⟩ := swap_away U2 hG hxy hxz.symm hyz.symm hg hb₂
    (.inl ⟨hmg2,hp22⟩)
  have hf3 : U3.col.colour f = b₁ := by
    rw [hz3 w f,hf2,Equiv.swap_apply_of_ne_of_ne hgb₁.symm hbne]
  have hmB2 : U3.col.Missing z b₂ := (hm3 b₂).2 (by rw [Equiv.swap_apply_right]; exact hmg2)
  have hc3 : ¬ U3.col.Missing z c := by
    intro h
    have hh := (hm3 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₂] at hh
    exact hc2 hh
  obtain ⟨U4,hy4,hm4,hz4⟩ := swap_away U3 hG hxy hxz.symm hyz.symm hc hb₂
    (.inr ⟨hc3,hmB2⟩)
  have hf4 : U4.col.colour f = b₁ := by
    rw [hz4 w f,hf3,Equiv.swap_apply_of_ne_of_ne hcb₁.symm hbne]
  have hmc4 : U4.col.Missing z c := (hm4 c).2 (by rw [Equiv.swap_apply_left]; exact hmB2)
  exact two_edge_obstruction U4 hG hxy hxz hyz e f
    ((hy4 w e).trans ((hy3 w e).trans ((hy2 w e).trans (hy1 w e)))) hf4 hc hb₁ hmc4

/-- With two complementary missing colours at y, every colour is
present at z on the actual path x-y-w-z. -/
theorem tight_path_no_missing (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    {w z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w)
    {b₁ b₂ : Fin k} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ∀ p, ¬ T.col.Missing z p := by
  classical
  intro p hp
  let c := T.col.colour e
  have hc := stem_mem T e
  have force {U : Table G x y k A} (he : U.col.colour e = c)
      {b : Fin k} (hb : b ∉ A) (hm : U.col.Missing z b) : False := by
    have hn : ¬ U.col.Missing z c := by
      intro h
      exact stem_not_missing U hG hxy hxz hyz e f hb₁ hb₂ hbne (he.symm ▸ h)
    obtain ⟨W,hy,hmW,_⟩ := swap_away U hG hxy hxz.symm hyz.symm hc hb
      (.inr ⟨hn,hm⟩)
    have hm' : W.col.Missing z c := (hmW c).2 (by rw [Equiv.swap_apply_left]; exact hm)
    exact stem_not_missing W hG hxy hxz hyz e f hb₁ hb₂ hbne
      (((hy w e).trans he).symm ▸ hm')
  by_cases hA : p ∈ A
  · by_cases hm : T.col.Missing z b₁
    · exact force rfl hb₁ hm
    · obtain ⟨U,hy,hmU,_⟩ := swap_away T hG hxy hxz.symm hyz.symm hA hb₁
        (.inl ⟨hp,hm⟩)
      have hm' : U.col.Missing z b₁ := (hmU b₁).2 (by rw [Equiv.swap_apply_right]; exact hp)
      exact force (hy w e) hb₁ hm'
  · exact force rfl hA hp

end Main7A2.TightPalette

namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- The full remote degree conclusion for a true tight root whose
second endpoint is not full. General palette, no external path axiom. -/
theorem tight_path_full_of_second_nonfull {k : ℕ} (hG : ¬ HasKColouring G k)
    {x y w z : V} (e : G.Adj x y)
    (ht : G.degree x + G.degree y = k+2) (hy : G.degree y < k)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (eyw : G.Adj y w) (ezw : G.Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x y) k) : G.degree z = k := by
  classical
  obtain ⟨A,T,hT⟩ := TightPalette.exists_table hG e ht φ
  have hcount := T.col.degree_add_fanMissing e y
  simp only [or_true,ite_true] at hcount
  have hB : 2 ≤ (T.col.retainedMissing univ y).card := by omega
  obtain ⟨b₁,hb₁⟩ := Finset.card_pos.mp (show 0 < (T.col.retainedMissing univ y).card by omega)
  obtain ⟨b₂,hb₂,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b₁} : Finset (Fin k)).card < (T.col.retainedMissing univ y).card by simp; omega)
  have hm₁ : b₁ ∉ A := (T.missY b₁).1 (Finset.mem_filter.mp hb₁).2
  have hm₂ : b₂ ∉ A := (T.missY b₂).1 (Finset.mem_filter.mp hb₂).2
  have hd : b₁ ≠ b₂ := fun h => hne (by simp [h])
  have e' : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have f' : (FanRoot G x y).Adj z w := fanRoot_adj_of_ne ezw hxz.symm hyz.symm
  have hn := TightPalette.tight_path_no_missing T hG e.ne hxz hyz e' f' hm₁ hm₂ hd
  have hcard : (T.col.retainedMissing univ z).card = 0 := by
    by_contra h
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (T.col.retainedMissing univ z).card by omega)
    exact hn q (Finset.mem_filter.mp hq).2
  have hdeg := T.col.degree_add_fanMissing e z
  rw [if_neg (fun h => h.elim hxz.symm hyz.symm),hcard] at hdeg
  omega

end Main7A2
