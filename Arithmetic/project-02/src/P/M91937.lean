import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)


namespace w246480

open MeasureTheory Set Filter Topology
open w772194 (v506607 w117638 w984732 w553128)
open scoped ContDiff

theorem w770991 (hk : w032377) (hw : w823998) {n : ℕ} {B : Set (v506607 n)} {w g : v506607 n → ℂ}
    {v : v506607 n → v506607 n} (hB : IsOpen B) (hwk : w306520 B w v) (hg : ContDiffOn ℝ ∞ g B)
    (w247319 : ∀ ξ ∈ B, w466165 g ξ = v ξ) :
    ∃ f : v506607 n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, w466165 f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have w172686 : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn w172686
  have w579418 : ∀ θ, w553128 B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * w117638 θ y (w984732 j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, w003454⟩ := hk.second.parts n B g θ (w984732 j) hB hg hθ
    have hpg : ∫ y in B, g y * w117638 θ y (w984732 j) = -∫ y in B, w117638 g y (w984732 j) * θ y := w003454
    have hw1 : ∫ y in B, w y * w117638 θ y (w984732 j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => w117638 θ z (w984732 j)) := hdt.2.1.isCompact
    have w733795 := hdt.2.2
    have hc : ContinuousOn (fun z => w117638 θ z (w984732 j)) (tsupport fun z => w117638 θ z (w984732 j)) :=
      hdt.1.continuous.continuousOn
    have w674330 : IntegrableOn (fun y => w y * w117638 θ y (w984732 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => w117638 θ z (w984732 j)) ?_ w172686 ?_
      · exact ((hwk.1.mono_set w733795).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have w399631 : IntegrableOn (fun y => g y * w117638 θ y (w984732 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => w117638 θ z (w984732 j)) ?_ w172686 ?_
      · exact ((hgl.mono_set w733795).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * w117638 θ y (w984732 j) =
        (∫ y in B, w y * w117638 θ y (w984732 j)) - ∫ y in B, g y * w117638 θ y (w984732 j) := by
      have := integral_sub w674330 w399631
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, w117638 g y (w984732 j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun w172686 fun ξ hξ => by
        show w466165 g ξ j * θ ξ = v ξ j * θ ξ
        rw [w247319 ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) w579418
  have han := ((hk.w499379 n B hB).1 h hh).1
  have w270960 : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add w270960, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have w117276 : DifferentiableAt ℝ h ξ :=
      (w270960.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : w466165 h ξ = 0 := (hk.first.w499379 n h ξ w117276).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (w984732 j) dg w117276).2.1
    show w117638 (fun z => g z + h z) ξ (w984732 j) = v ξ j
    rw [this, ← w247319 ξ hξ]
    show w466165 g ξ j + w466165 h ξ j = w466165 g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem w774105 (hk : w389590) (hw : w823998) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : w310941 Y n) (hC : C.w767388) (u : Y → ℂ) (v : Y → v506607 n)
    (w573381 : C.v307400 v) (hu : ∀ O σ, C.w166675 O σ → w306520 O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.v202846) :
    ∃ (B : Set (v506607 n)) (f : v506607 n → ℂ), C.w166675 B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, w466165 f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, w538510⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := w573381 x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.w166675 (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, w698407⟩ := w770991 hk.tow032377 hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨w538510, hxU⟩, hf1, hf2, w698407⟩

theorem v044035 : w301770 := by
  intro hk hw n Y _ _ C u v hC w573381 hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.w265654 := hk.germ n Y C hC
  have hM : C.w370008 := hk.mass n Y C hC
  choose! B f hB using w774105 hk hw C hC u v w573381 hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.v202846, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.v202846 := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', w310462, w171610, -, w047237⟩ := hB _ hy
    rw [hpy] at w310462
    obtain ⟨T, hT, w132871, w514293⟩ := eventually_nhds_iff.1 ((hG.w793227 _ _ hS).2 ξ hξ)
    have w909655 : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (w132871.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right w047237
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem w909655.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 w909655 (w171610.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨w514293, hξ⟩, w310462⟩
  have hloc : ∀ x ∈ C.v202846, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show w466165 (u' ∘ C.sec x) (C.p x) = v x
    have e : w466165 (u' ∘ C.sec x) (C.p x) = w466165 (f x) (C.p x) := by
      funext j
      simp only [w466165, w772194.w117638, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.w752600 x hx]
  · have hSo : ∀ x ∈ C.v202846, IsOpen (C.sec x '' B x) := fun x hx => (hG.w793227 _ _ (hB x hx).1).1
    obtain ⟨T, w416322, w236722, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.v202846 (fun x => C.sec x '' B x) hSo
    have hcov : C.v202846 ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.w752600 x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (w416322 hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) w236722]
      intro x w254762
      have hx := w416322 w254762
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.w605475 _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.w709814, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end w246480

theorem w246480 : w301770 := by
  exact w246480.v044035

end w439130.w705092.v651840
