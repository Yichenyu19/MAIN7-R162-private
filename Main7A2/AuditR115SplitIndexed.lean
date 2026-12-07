import Main7A2.AuditR114SplitTerminalRows
import Main7A2.AuditR114DetachedSwap
import Main7A2.AuditR114DetachedPatterns
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V} {n : Nat}
variable (w : Fin n → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

theorem reverse_split_index_rows (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    {t : V} (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (htw : ∀ i, t ≠ w i)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (I : Finset (Fin n)) (l : (FanRoot G x s).Adj x t) (ρ τ : Equiv.Perm (Fin 7))
    {a m k : Fin 7} (hm : φ.Missing x m) (ha : φ.Missing s a)
    (haz : φ.Missing z a) (hmt : φ.Missing t k) (hkz : φ.Missing z k)
    (hρ : ρ m = a) (hterminal : ρ (φ.colour l) = k)
    (hrow : ∀ i ∈ I, ρ (φ.colour (f i)) = φ.colour (g i))
    (hrowZ : ∀ i ∈ I, τ (φ.colour (g i)) = φ.colour (f i))
    (hfixX : ∀ c, c ≠ m → c ≠ φ.colour l → (∀ i ∈ I, c ≠ φ.colour (f i)) → ρ c = c)
    (hfixZ : ∀ c, c ≠ a → c ≠ k → (∀ i ∈ I, c ≠ φ.colour (g i)) → τ c = c) : False := by
  classical
  let S := I.image w
  have htS : t ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact htw i he.symm
  have hxS : x ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (f i).ne he.symm
  have hzS : z ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (g i).ne he.symm
  have hsS : s ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (fanRoot_adj_iff.mp (f i)).2 (by rw [he])
  let ix (v : V) (hv : v ∈ S) : Fin n := Classical.choose (mem_image.mp hv)
  have ix_mem (v : V) (hv : v ∈ S) : ix v hv ∈ I :=
    (Classical.choose_spec (mem_image.mp hv)).1
  have ix_eq (v : V) (hv : v ∈ S) : w (ix v hv) = v :=
    (Classical.choose_spec (mem_image.mp hv)).2
  let F (v : V) (hv : v ∈ S) : (FanRoot G x s).Adj x v := ix_eq v hv ▸ f (ix v hv)
  let J (v : V) (hv : v ∈ S) : (FanRoot G x s).Adj z v := ix_eq v hv ▸ g (ix v hv)
  have Fcol (v : V) (hv : v ∈ S) : φ.colour (F v hv) = φ.colour (f (ix v hv)) := by
    generalize h : ix v hv = i
    have he : w i = v := h ▸ ix_eq v hv
    subst v
    rfl
  have Jcol (v : V) (hv : v ∈ S) : φ.colour (J v hv) = φ.colour (g (ix v hv)) := by
    generalize h : ix v hv = i
    have he : w i = v := h ▸ ix_eq v hv
    subst v
    rfl
  apply reverse_private_rows_split hc e hzx hzs hn htx htz hts hpriv S htS hxS hzS hsS F J φ l ρ τ k hmt hterminal
    (fun v hv => by rw [Fcol v hv,Jcol v hv]; exact hrow _ (ix_mem v hv))
    (fun v hv => by rw [Fcol v hv,Jcol v hv]; exact hrowZ _ (ix_mem v hv)) ?_ ?_ hm ha hρ
  · intro v hv hn hvt
    apply hfixX _ (fun he => hm hv he) (φ.proper hv l hvt)
    intro i hi he
    have hne : v ≠ w i := fun h => hn (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact φ.proper hv (f i) hne he
  · intro v hv hn
    apply hfixZ _ (fun he => haz hv he) (fun he => hkz hv he)
    intro i hi he
    have hne : v ≠ w i := fun h => hn (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact φ.proper hv (g i) hne he

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.reverse_split_index_rows
