import Main7A2.CollabPrivateZeroFanRows
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

include f g in
/-- No zero-overlap table can contain the private fan with a common vacancy.
All intermediate operations are actual component exchanges. -/
theorem collab_zero_fan_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hts : t ≠ s) (htz : t ≠ z) (hw : Function.Injective w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ha : φ.Missing s (φ.colour l))
    {r : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hz : ∀ c, φ.Missing z c ↔ c ∈ commonPresent φ) : False := by
  classical
  obtain ⟨i,hi⟩ := collab_zero_fan_row w f g hc e dx ds hzx hzs hn hts htz hw φ l ha hr hrt hz
  have clash (χ : ProperEdgeColouring (FanRoot G x s) 7)
      (ha' : χ.Missing s (χ.colour l)) (hr' : r ∈ commonPresent χ)
      (hrt' : χ.Missing t r) (hrz' : χ.Missing z r)
      (hf' : χ.colour (f i) = r) (hm' : χ.Missing x (χ.colour (g i))) : False := by
    let m := χ.colour (g i)
    have hlink := collab_private_fan_lock hc e hts χ l ha' hm' hr' hrt'
    have htm : ¬ χ.Missing t m := fun h =>
      l.ne (NearOrbit.isolated_of_two_missing χ hrt' h hlink)
    have epX := NearOrbit.endpoint_of_present_missing χ (mem_filter.mp hr').2.1 hm'
    have epT := NearOrbit.endpoint_of_missing_present χ hrt' htm
    have epZ := NearOrbit.endpoint_of_missing_present χ hrz' (fun h : χ.Missing z m => h (g i) rfl)
    have p₁ : (χ.twoColour r m).Adj x (w i) := ⟨f i,.inl hf'⟩
    have p₂ : (χ.twoColour r m).Adj z (w i) := ⟨g i,.inr rfl⟩
    exact χ.three_kempe_ends_separate l.ne hzx.symm htz epX epT epZ hlink.symm
      (p₁.reachable.trans p₂.reachable.symm)
  by_cases hbM : φ.Missing x (φ.colour (g i))
  · exact clash φ ha hr hrt ((hz r).2 hr) hi hbM
  let b := φ.colour (g i)
  have hbN : φ.Missing s b := by
    by_contra h
    exact (hz b).2 (mem_filter.mpr ⟨mem_univ _,hbM,h⟩) (g i) rfl
  let M := φ.retainedMissing univ x
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 8 at h
    omega
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨d,hd,hdm⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m}:Finset (Fin 7)).card < M.card by simp; omega)
  have hmX := (mem_filter.mp hm).2
  have hdX := (mem_filter.mp hd).2
  have hdm' : d ≠ m := fun h => hdm (by simp [h])
  have hmr : m ≠ r := fun h => (mem_filter.mp hr).2.1 (h ▸ hmX)
  have hdr : d ≠ r := fun h => (mem_filter.mp hr).2.1 (h ▸ hdX)
  have hbr : b ≠ r := fun h => (mem_filter.mp hr).2.2 (h ▸ hbN)
  have hbm : b ≠ m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hmX (h ▸ hbN)⟩
  have hbd : b ≠ d := fun h => hc.no_seven_colour ⟨φ.restoreEdge d hdX (h ▸ hbN)⟩
  obtain ⟨ψ,hx,hs,hf,ht,hg,hz'⟩ := collab_private_fan_exterior_swap hc e hts htz hzx φ l ha hmX hr hrt
    (.inl ⟨(hz r).2 hr,fun h => (mem_filter.mp ((hz m).1 h)).2.1 hmX⟩)
  have hmz : ψ.Missing z m := (hz' m).2 (by rw [Equiv.swap_apply_right]; exact (hz r).2 hr)
  have hgb : ψ.colour (g i) = b := (hg _ _).trans (Equiv.swap_apply_of_ne_of_ne hbr hbm)
  let D : Finset (Fin 7) := {m,b}
  obtain ⟨χ,hS,hbz,hcol⟩ := global_cross hc e ψ hzx hzs (A := D) (a := b) (b := m)
    (by simp [D]) (by simp [D]) (.inr ⟨(hs b).2 hbN,(hx m).2 hmX⟩) hmz
  have hmhead : χ.colour (g i) = m := by rw [hcol _ _,hgb,Equiv.swap_apply_left]
  let E : Finset (Fin 7) := {d,b}
  obtain ⟨η,hT,hdz,hcol'⟩ := global_cross hc e χ hzx hzs (A := E) (a := d) (b := b)
    (by simp [E]) (by simp [E]) (.inl ⟨(hS.1 d).2 ((hx d).2 hdX),(hS.2.1 b).2 ((hs b).2 hbN)⟩) hbz
  have hmhead' : η.colour (g i) = m := by
    rw [hcol' _ _,hmhead,Equiv.swap_apply_of_ne_of_ne hdm'.symm hbm.symm]
  have hηx (c : Fin 7) : η.Missing x c ↔ φ.Missing x c := (hT.1 c).trans ((hS.1 c).trans (hx c))
  have hηs (c : Fin 7) : η.Missing s c ↔ φ.Missing s c := (hT.2.1 c).trans ((hS.2.1 c).trans (hs c))
  have hηf {v : V} (a : (FanRoot G x s).Adj x v) : η.colour a = φ.colour a :=
    (hT.2.2.1 _ a).trans ((hS.2.2.1 _ a).trans (hf _ a))
  have hηr : r ∈ commonPresent η :=
    mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hr).2.1 ((hηx r).1 h),
      fun h => (mem_filter.mp hr).2.2 ((hηs r).1 h)⟩
  have hηt : η.Missing t r := (hT.2.2.2.2.2 t r (by simp [E,hdr.symm,hbr.symm])).2
    ((hS.2.2.2.2.2 t r (by simp [D,hmr.symm,hbr.symm])).2 ht)
  have hηa : η.Missing s (η.colour l) := by rw [hηf l]; exact (hηs _).2 ha
  have hηrz : ¬ η.Missing z r := by
    intro h
    have h' := (hS.2.2.2.2.2 z r (by simp [D,hmr.symm,hbr.symm])).1
      ((hT.2.2.2.2.2 z r (by simp [E,hdr.symm,hbr.symm])).1 h)
    have hmz' : φ.Missing z m := by
      have hh := (hz' r).1 h'
      rwa [Equiv.swap_apply_left] at hh
    exact (mem_filter.mp ((hz m).1 hmz')).2.1 hmX
  obtain ⟨ξ,hx',hs',hf',ht',hg',hz''⟩ := collab_private_fan_exterior_swap hc e hts htz hzx η l hηa
    ((hηx d).2 hdX) hηr hηt (.inr ⟨hηrz,hdz⟩)
  have hξr : r ∈ commonPresent ξ :=
    mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hηr).2.1 ((hx' r).1 h),
      fun h => (mem_filter.mp hηr).2.2 ((hs' r).1 h)⟩
  have hξa : ξ.Missing s (ξ.colour l) := by rw [hf' _ l]; exact (hs' _).2 hηa
  have hξrz : ξ.Missing z r := (hz'' r).2 (by rw [Equiv.swap_apply_left]; exact hdz)
  have hξhead : ξ.colour (g i) = m := by rw [hg' _ _,hmhead',Equiv.swap_apply_of_ne_of_ne hmr hdm'.symm]
  exact clash ξ hξa hξr ht' hξrz ((hf' _ _).trans ((hηf _).trans hi))
    (hξhead.symm ▸ (hx' m).2 ((hηx m).2 hmX))

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_zero_fan_impossible
