import Main7A2.AuditR115DetachedFinish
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

include f g in
/-- The double-complementary-colour branch is impossible in every
actual 5--6 root table of the private-two-common configuration. -/
theorem double_palette_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (dz : G.degree z = 5) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hR : ∀ c ∈ commonPresent φ, ¬ φ.Missing z c) : False := by
  classical
  obtain ⟨ψ,hs,hz⟩ := normalize_double hc e ds dz hzx hzs φ hR
  have hz' : ψ.retainedMissing univ z = ψ.retainedMissing univ s := by
    rw [hz]
    ext c
    simp only [retainedMissing,mem_filter,mem_univ,true_and]
    exact (hs.2.1 c).symm
  obtain ⟨r,hr⟩ := six_missing_singleton e dt htx hts ψ
  have hrt : ψ.Missing t r := by
    have hh : r ∈ ψ.retainedMissing univ t := by rw [hr]; simp
    exact (mem_filter.mp hh).2
  have hR' := double_terminal_common w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j hz' hrt
  obtain ⟨χ,a,m,ha,haz,hm,hmz,hrχ,hrtχ,hp,_,hheads⟩ :=
    double_prepare w f g hc e dx ds hzx hzs hn hw htw hqw htq ψ l j hz' hR' hrt
  obtain ⟨η,hX,hS,hazη,hrzη,hrtη,hrη,hpre,hheadsη⟩ :=
    double_detached_swap_prefix w f g hc e dz dt hzx hzs hn htx htz hts hpriv hw htw χ l
      ha haz hm hmz hrχ hrtχ hp hheads
  exact detached_impossible w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq η l j
    ((hS a).2 ha) hazη hrη hrtη hrzη hpre hheadsη

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_palette_impossible
