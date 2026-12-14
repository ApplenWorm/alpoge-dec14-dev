import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w468690

open w772194 (v506607)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : w310941 Y n}

lemma w606895 {O : Set (v506607 n)} {σ : v506607 n → Y} : C.w166675 O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma w173565 {O : Set (v506607 n)} {σ : v506607 n → Y} (h : C.w166675 O σ) {ξ : v506607 n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := w606895.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma w777757 {O : Set (v506607 n)} {σ : v506607 n → Y} (h : C.w166675 O σ) {ξ : v506607 n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := w606895.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma w368360 {O : Set (v506607 n)} {σ : v506607 n → Y} (h : C.w166675 O σ) {ξ : v506607 n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.v202846 := by
  obtain ⟨-, h2, -, h4⟩ := w606895.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma w234474 (hC : C.w767388) {y : Y} (hy : y ∈ C.v202846) {τ : v506607 n → Y} {ξ : v506607 n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma w932489 (hC : C.w767388) {O : Set (v506607 n)} {σ : v506607 n → Y} (h : C.w166675 O σ)
    {ξ : v506607 n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  w234474 hC (w368360 h hξ) (w173565 h hξ) rfl ((w777757 h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma w897383 [T2Space Y] {τ τ' : v506607 n → Y} {ξ : v506607 n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (w713276 : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, w573381, huv⟩ := t2_separation_nhds w713276
  filter_upwards [hc.eventually hu, hc'.eventually w573381] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma w999310 (hC : C.w767388) {x : Y} (hx : x ∈ C.v202846) :
    (∃ O, C.w166675 O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma w686596 (w537204 : w032377) (hC : C.w767388) : C.w265654 := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (w999310 hC hx).2, ?w305471, fun O σ hO => ?w793227, ?unique,
    ?proper, ?smooth, ?pull, ?w499379, ?lift⟩
  case restrict =>
    intro B hB w287275
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.v202846 := w287275 hx
      obtain ⟨O, hO, w538510⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := w606895.1 hO
      exact ⟨⟨O ∩ B, w606895.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, w538510, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc w699123
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (w699123.trans w287275)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := w606895.1 (hs i)
      exact w606895.2 ⟨h1, w699123, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have w423081 : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [w423081]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 w287275]
  case w305471 =>
    intro x hx
    obtain ⟨O, hO, w538510⟩ := (w999310 hC hx).1
    filter_upwards [w777757 hO w538510] with ξ hξ
    exact ⟨w368360 hO hξ.1, hξ.2, w932489 hC hO hξ.1⟩
  case w793227 =>
    refine ⟨?_, fun ξ hξ => w932489 hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := w606895.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((w932489 hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (w368360 hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO w494166 hpre ⟨w545084, w315680, he⟩ ξ₁ w665027
    by_contra w621076
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := w932489 hC hO hξ
      have b := w234474 hC (w368360 hO hξ) (w173565 w494166 hξ) h.symm
        ((w777757 w494166 hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, w826106, w296032, w663548⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (w897383 (w173565 hO hξ)
            (w173565 w494166 hξ) h)))
      ⟨w545084, w315680, mem_interior_iff_mem_nhds.2 (hopen w545084 w315680 he)⟩
      ⟨ξ₁, w665027, mem_interior_iff_mem_nhds.2 (w897383 (w173565 hO w665027) (w173565 w494166 w665027) w621076)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset w296032
    have w573381 : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset w663548
    exact w573381 hu
  case proper =>
    intro K hK w594884
    have w005232 : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (w594884 hξ)
    choose! ε hε0 w567088 using hε
    have w217862 : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → v506607 n → Y), ξ ∈ K → C.v149832 (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (w567088 ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using w217862
    obtain ⟨t, w858620, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : v506607 n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) w005232 ?_
    · have w860222 := w858620 ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := w606895.1 ((hσ ξ w860222).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ w860222)))
    · intro z hz
      obtain ⟨ξ, w532001, w596079⟩ := mem_iUnion₂.1 (hcov hz)
      have w860222 := w858620 ξ w532001
      have w490566 : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 w596079) (half_lt_self (hε0 ξ w860222)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ w860222).2 (C.p z) w490566).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, w532001, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 w596079))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (w368360 hO hξ)
      rw [(w606895.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((w932489 hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, w538510⟩ := (w999310 hC hx).1
    filter_upwards [w777757 hO w538510] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case w499379 =>
    intro f hf
    have hat : ∀ O σ, C.w166675 O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (w368360 hO hξ)
      rw [(w606895.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((w932489 hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.v202846, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, w538510⟩ := (w999310 hC hx).1
      exact ((w537204.w499379 n O (w606895.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) w538510
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs w082701
    obtain ⟨hOo, w867710, -, h4⟩ := w606895.1 hO
    have w660186 : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [w932489 hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.v202846, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx w538510
      obtain ⟨⟨O', w494166, w695598⟩, w547274⟩ := w999310 hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := w082701 ht
        have w713276 : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [w547274]
          exact fun h => w538510 ⟨_, hξ, h.symm⟩
        filter_upwards [w897383 (w173565 w494166 w695598) (w173565 hO hξ) w713276, w777757 w494166 w695598]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', w018422, he⟩
        have : η' = η := by rw [← h4 η' w018422, he, h2.2]
        subst this
        exact h1 he.symm
      · have w000881 : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [w000881, w777757 w494166 w695598] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, w082701.trans w867710, fun x hx ht => ?_⟩,
      fun x hx => ⟨w660186 x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (w660186 x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end w468690

theorem w468690 : w458646 := by
  intro w537204 n Y _ _ C hC
  exact _root_.w439130.w705092.v651840.w468690.w686596 w537204 hC

end w439130.w705092.v651840
