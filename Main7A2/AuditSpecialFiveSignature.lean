import Main7A2.AuditSpecialBRealDonors

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The second low endpoint cannot share another physical support
with the centre, even when it has degree five. -/
theorem second_low_no_common_le_five (hc : SevenCritical G)
    {x y s w : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (eys : G.Adj y s) (eyw : G.Adj y w) (esw : G.Adj s w)
    (hxw : x ≠ w) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have e := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have g := fanRoot_adj_of_ne esw hsx eys.ne.symm
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e esw.ne.symm (h.trans he.symm)
  have hes : φ.colour e.symm = γ := (φ.symmetric e).symm.trans he
  have hg := AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hs hxw hsx.symm
    eys.ne φ γ hpx hpy f hf g (fun h => h e.symm hes)
  exact φ.proper g e.symm eyw.ne.symm (hg.trans hes.symm)

/-- With beta missing at the remote endpoint, any spare missing
colour of the second low endpoint that is present remotely is the
actual arm colour. -/
theorem special_spare_present_leg (hc : SevenCritical G)
    {x y s w z : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsz : s ≠ z) (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β a : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (hsa : φ.Missing s a) (haβ : a ≠ β) (haγ : a ≠ γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hzβ : φ.Missing z β) (hza : ¬ φ.Missing z a) :
    φ.colour g = a := by
  by_contra hga
  obtain ⟨ψ,hx',hy',hyβ,hsβ',hzβ',hg'⟩ :=
    special_remote_exchange hc hxy hx hy hxz hyz hsz φ γ β a hpx hpy
      hβ hsβ hsa haβ haγ hzβ hza g hga
  have hleg := special_beta_present_leg hc hxy hx hy hs hsx hz hxw hxz hyz
    hsz hws ψ γ β hx' hy' hyβ hsβ' e f g hzβ'
  exact hzβ g (hg'.symm.trans hleg)

/-- Full equality signature for the remaining remote five--five
configuration. All three colours are actual physical colours in
one normalized table; exactly one is the leg and the other two
are missing at z. -/
theorem special_five_signature (hc : SevenCritical G)
    {x y s w z : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 5) (hsx : s ≠ x)
    (hz : G.degree z = 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsz : s ≠ z) (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β a : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (hsa : φ.Missing s a) (haβ : a ≠ β) (haγ : a ≠ γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w) :
    (φ.colour g = γ ∧ φ.Missing z β ∧ φ.Missing z a) ∨
    (φ.colour g = β ∧ φ.Missing z γ ∧ φ.Missing z a) ∨
    (φ.colour g = a ∧ φ.Missing z β ∧ φ.Missing z γ) := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hβγ : β ≠ γ := fun h => hpy (h ▸ hβ)
  have lockγ (hp : ¬ φ.Missing z γ) : φ.colour g = γ :=
    AuditTight.remote_present_arm_colour_le_five hc hxy hx hy (by omega)
      hxw hxz hyz φ γ hpx hpy f hf g hp
  have lockβ (hp : ¬ φ.Missing z β) : φ.colour g = β :=
    special_beta_present_leg hc hxy hx hy (by omega) hsx (by omega)
      hxw hxz hyz hsz hws φ γ β hpx hpy hβ hsβ e f g hp
  have locka (hm : φ.Missing z β) (hp : ¬ φ.Missing z a) : φ.colour g = a :=
    special_spare_present_leg hc hxy hx hy (by omega) hsx (by omega)
      hxw hxz hyz hsz hws φ γ β a hpx hpy hβ hsβ hsa haβ haγ e f g hm hp
  by_cases hb : φ.Missing z β
  · by_cases hg : φ.Missing z γ
    · have ha : ¬ φ.Missing z a := by
        intro hm
        let M := φ.retainedMissing univ z
        have hcM := φ.degree_add_fanMissing hxy z
        simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero,hz] at hcM
        have hsub : ({β,γ,a} : Finset (Fin 7)) ⊆ M := by
          intro v hv
          simp only [mem_insert,mem_singleton] at hv
          rcases hv with h | h | h
          · subst v; simp [M,retainedMissing,hb]
          · subst v; simp [M,retainedMissing,hg]
          · subst v; simp [M,retainedMissing,hm]
        have hcard := card_le_card hsub
        simp [hβγ,haβ,haγ,haβ.symm,haγ.symm] at hcard
        change 5 + M.card = 7 at hcM
        omega
      exact .inr (.inr ⟨locka hb ha,hb,hg⟩)
    · have hleg := lockγ hg
      have ha : φ.Missing z a := by
        by_contra hn
        exact haγ ((locka hb hn).symm.trans hleg)
      exact .inl ⟨hleg,hb,ha⟩
  · have hleg := lockβ hb
    have hg : φ.Missing z γ := by
      by_contra hn
      exact hβγ (hleg.symm.trans (lockγ hn))
    obtain ⟨ψ,hxp,hyp,hyγ,hsγ,hM,hcol,_⟩ :=
      special_swap_common hc hxy hx hy (by omega) hsx φ γ β hpx hpy hβ hsβ e
    have hsa' : ψ.Missing s a := by
      intro v ed h
      by_cases hv : v = y
      · subst v
        have he' := second_low_stem_gamma hc hxy hx hy (by omega) hsx ψ β hxp hyp e
        exact haβ (h.symm.trans ((ψ.symmetric e).symm.trans he'))
      · have hvS : v ≠ s := ed.ne.symm
        have hcol' : ψ.colour ed.symm = φ.colour ed.symm := hcol v s hv hvS ed.symm
        exact hsa ed ((φ.symmetric ed).trans (hcol'.symm.trans
          ((ψ.symmetric ed).symm.trans h)))
    have hzγ : ψ.Missing z γ := (hM z hyz.symm hsz.symm γ).2 hg
    have ha : φ.Missing z a := by
      by_contra hn
      have hna : ¬ ψ.Missing z a := fun h => hn ((hM z hyz.symm hsz.symm a).1 h)
      have hf' := special_spare_present_leg hc hxy hx hy (by omega) hsx (by omega)
        hxw hxz hyz hsz hws ψ β γ a hxp hyp hyγ hsγ hsa' haγ haβ
        e f g hzγ hna
      exact haβ (hf'.symm.trans ((hcol z w hyz.symm hsz.symm g).trans hleg))
    exact .inr (.inl ⟨hleg,hg,ha⟩)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.second_low_no_common_le_five
#print axioms Main7A2.AuditSpecial.special_spare_present_leg
#print axioms Main7A2.AuditSpecial.special_five_signature
