import P.M51216

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)

private lemma w073607 {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] {f : E → B} {s : Set B}
    (hf : IsCoveringMapOn f s) (hc : Continuous f) (hfin : ∀ x ∈ s, (f ⁻¹' {x}).Finite) {D : Set B}
    (hD : IsCompact D) (hDs : D ⊆ s) : IsCompact (f ⁻¹' D) := by
  have key : ∀ x ∈ D, ∃ N ∈ 𝓝 x, IsCompact (f ⁻¹' N) := by
    intro x hx
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x (hDs hx)
    obtain ⟨N, hN, w679236, w291209⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨N, hN, ?_⟩
    have : Finite (f ⁻¹' {x}) := (hfin x (hDs hx)).to_subtype
    have w761541 : IsCompact (Subtype.val ⁻¹' N : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 w679236]
      exact w291209
    have hcomp : IsCompact (Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' N : Set U) ×ˢ univ))) :=
      ((w761541.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert hcomp using 1
    ext e
    constructor
    · intro he
      have heU : e ∈ f ⁻¹' U := w679236 he
      refine ⟨⟨e, heU⟩, ⟨H ⟨e, heU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show ((H ⟨e, heU⟩).1 : B) ∈ N
      rw [hH]
      exact he
    · rintro ⟨e', ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      have h := hH (H.symm q)
      rw [H.apply_symm_apply] at h
      show f (H.symm q : E) ∈ N
      rw [← h]
      exact hq
  choose! N hN w291209 using key
  obtain ⟨t, w250137, hcover⟩ := hD.elim_nhds_subcover N hN
  have hc' : IsCompact (⋃ x ∈ t, f ⁻¹' N x) := t.isCompact_biUnion fun x hx => w291209 x (w250137 x hx)
  refine hc'.of_isClosed_subset (hD.isClosed.preimage hc) ?_
  intro e he
  simpa using hcover he

private lemma w553796 {Y : Type} [TopologicalSpace Y] {C : w166840 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hC : C.w169128)
    (hp : ContinuousOn C.p C.Ω) (w234761 : C.w038698 β e σ r) {φ : Y → ℝ} (hφ : ContinuousOn φ C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ i s)| ≤ c) : ∃ M, ∀ y ∈ C.Ω, φ y ≤ M := by
  unfold w166840.w038698 at w234761
  obtain ⟨hr, hroots, hσ, hcov⟩ := w234761
  have hδ : ∀ i, ∃ δ > (0 : ℝ), ∃ c, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → |φ (σ i s)| ≤ c := by
    intro i
    obtain ⟨c, hc⟩ := hb i
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hc
    exact ⟨δ, hδ, c, fun s hs hsδ => h ⟨mem_ball_zero_iff.2 hsδ, hs⟩⟩
  choose δ w082940 c hc using hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => h.2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < δ i ^ e i :=
    Filter.eventually_all.2 fun i =>
      eventually_of_mem (Ioo_mem_nhdsGT (pow_pos (w082940 i) _)) fun _ h => h.2
  obtain ⟨ρ, w401770, hρr, w013169⟩ := ((eventually_mem_nhdsWithin).and (h1.and h2)).exists
  have w401770 : (0 : ℝ) < ρ := w401770
  set D : Set (v506607 1) :=
    {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖} with hD
  have w058356 : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({ξ : v506607 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
        {ξ | ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖})
      refine (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp ((continuous_apply 0).sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : v506607 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 w401770.le)).2 fun j => ?_
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hDs : D ⊆ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} := by
    intro ξ hξ h0
    have w474137 : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have := hξ.2 (ξ 0) (by rwa [← w474137])
    simp only [sub_self, norm_zero] at this
    linarith
  have hfin : ∀ ξ ∈ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0}, (C.Ω.domRestrict C.p ⁻¹' {ξ}).Finite :=
    fun ξ _ => (Set.Finite.preimage Subtype.val_injective.injOn (hC.2.2.2 ξ)).subset
      fun y hy => ⟨y.2, hy⟩
  have hKc := (w073607 hC.2.2.1
    (continuousOn_iff_continuous_domRestrict.1 hp) hfin w058356 hDs).image continuous_subtype_val
  have w099806 : Subtype.val '' (C.Ω.domRestrict C.p ⁻¹' D) ⊆ C.Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨M₀, w140021⟩ := hKc.bddAbove_image (hφ.mono w099806)
  refine ⟨|M₀| + ∑ i, |c i|, fun y hy => ?_⟩
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases w492350 : C.p y ∈ D
  · have := w140021 ⟨y, ⟨⟨y, hy⟩, w492350, rfl⟩, rfl⟩
    linarith [le_abs_self M₀]
  have w448733 : ρ⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < ρ := by
    by_contra hcon
    push Not at hcon
    exact w492350 ⟨hcon.1, fun b hb => hcon.2 b hb⟩
  have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ w401770 hρr.le
  have hr' : r⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < r := by
    rcases w448733 with h | ⟨b, hb, h⟩
    · exact Or.inl (hinv.trans_lt h)
    · exact Or.inr ⟨b, hb, h.trans hρr⟩
  obtain ⟨⟨i, s⟩, ⟨hs, w619246⟩, -⟩ := hcov y hy hr'
  obtain ⟨-, w339873, -, w550502⟩ := hσ i
  have hpy : C.p y 0 = w946858 (β i) (e i) s := w619246 ▸ (w550502 s hs).2
  have ht : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have w740289 : ‖s‖ ^ e i < ρ := by
    cases hβ : β i with
    | none =>
      have hn : ‖C.p y 0‖ = (‖s‖ ^ e i)⁻¹ := by
        rw [hpy, hβ]
        simp [w946858, norm_inv, norm_pow]
      rcases w448733 with h | ⟨b, hb, h⟩
      · rw [hn] at h
        exact (inv_lt_inv₀ w401770 ht).1 h
      · exfalso
        have h1 := (hroots b hb).1
        have h2 := norm_sub_norm_le (C.p y 0) b
        have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := inv_strictAnti₀ ht hs.2
        rw [hn] at h2
        linarith
    | some b' =>
      have hb' := w339873 b' hβ
      have hn : ‖C.p y 0 - b'‖ = ‖s‖ ^ e i := by
        rw [hpy, hβ]
        simp [w946858, norm_pow]
      rcases w448733 with h | ⟨b, hb, h⟩
      · exfalso
        have h1 := (hroots b' hb').1
        have h2 := norm_sub_norm_le (C.p y 0) b'
        rw [hn] at h2
        linarith [hs.2]
      · by_cases w917417 : b = b'
        · rw [w917417, hn] at h
          exact h
        · exfalso
          have h1 := (hroots b' hb').2 b hb w917417
          have h2 : ‖b - b'‖ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := by
            calc ‖b - b'‖ = ‖(C.p y 0 - b') - (C.p y 0 - b)‖ := by congr 1; ring
              _ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := norm_sub_le _ _
          rw [hn] at h2
          linarith [hs.2]
  have hsδ : ‖s‖ < δ i := by
    by_contra w112245
    push Not at w112245
    have := pow_le_pow_left₀ (w082940 i).le w112245 (e i)
    linarith [w013169 i]
  have w398641 := hc i s hs.1 hsδ
  rw [w619246] at w398641
  have := (abs_le.1 w398641).2
  linarith [Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i),
    le_abs_self (c i), abs_nonneg M₀]

private lemma w583306 (w291618 : w742713) {n : ℕ} {X : Type} [TopologicalSpace X]
    {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ) : ContinuousOn φ U.Ω := by
  have hcont := (w291618 n X U hU).2.2.2.2.2.1
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hpos⟩ := hB
    have hsq : ContinuousOn (fun x => ∑ i, ‖W i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hcont _ (hW i).1).norm).pow 2
    exact (hsq.log fun x hx => (hpos x hx).1.ne').congr fun x hx => (hpos x hx).2
  | zero => exact continuousOn_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

private lemma w313028 {Y : Type} [TopologicalSpace Y] {C : w166840 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (w234761 : C.w038698 β e σ r)
    (i : Fin k) : C.w650034 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := w234761
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hlt : IsOpen {s : ℂ | ‖s‖ ^ e i < r} := isOpen_lt (continuous_norm.pow _) continuous_const
  have hopen : IsOpen (w940834 (e i) r) := isOpen_ne.inter hlt
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 (e i) r := by
    have h0 : {s : ℂ | ‖s‖ ^ e i < r} ∈ 𝓝 (0 : ℂ) :=
      hlt.mem_nhds (by simp [zero_pow he.ne', hr])
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  refine ⟨w000881.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  have heq : (fun s => w946858 (β i) (e i) s) =ᶠ[𝓝[≠] 0] fun s => C.p (σ i s) 0 :=
    w000881.mono fun s hs => (hmem s hs).2.symm
  refine MeromorphicAt.congr ?_ heq
  have w462571 : AnalyticAt ℂ (fun s : ℂ => s ^ e i) 0 := by fun_prop
  cases β i with
  | none => exact w462571.meromorphicAt.inv
  | some b => exact (analyticAt_const.add w462571).meromorphicAt

theorem w390999 : w142943 := by
  intro w727006 w586938 n X _ U A θ hU hθ w557112 w315002 Y _ C ι hC w839050 hmaps w245098
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering
  have w234483 : ContinuousOn (A.π ∘ ι) C.Ω := hcov.continuous.comp_continuousOn w839050
  refine w315002 Y C (A.π ∘ ι) hC w234483 hmaps w245098 ?_
  obtain ⟨k, β, e, σ, r, w234761⟩ := w727006.w076362 Y C hC.1
  have w691869 := ((w586938 n X U hU).2 1 Y C (A.π ∘ ι) hC.1 w234483 hmaps w245098).1
  have hφc : ContinuousOn (θ ∘ (A.π ∘ ι)) C.Ω :=
    (w583306 w727006.w793227 hU hθ).comp w234483 hmaps
  have hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(θ ∘ (A.π ∘ ι)) (σ i s)| ≤ c := by
    intro i
    have w972111 := w691869 (σ i) (w313028 w234761 i)
    obtain ⟨a, c, hc⟩ := ((w586938 n X U hU).1 _ w972111).2.2 θ hθ
    have hmono := w557112 _ a w972111 ⟨c, hc⟩
    have ha : a = 0 := by
      obtain ⟨-, -, hσ, -⟩ := id w234761
      obtain ⟨he, -, hcont, hmem⟩ := hσ i
      have w740289 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ e i < r := by
        have h0 : {ρ : ℝ | ρ ^ e i < r} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt (continuous_pow _) continuous_const).mem_nhds (by simp [zero_pow he.ne', w234761.1])
        exact nhdsWithin_le_nhds h0
      obtain ⟨ρ, hρ, hρr, w401770⟩ := (hmono.and (w740289.and self_mem_nhdsWithin)).exists
      have w645889 : ∀ t, circleMap 0 ρ t ∈ w940834 (e i) r := fun t =>
        ⟨circleMap_ne_center (ne_of_gt w401770), by rwa [norm_circleMap_zero, abs_of_pos w401770]⟩
      have hγ : ContinuousOn (fun t => ι (σ i (circleMap 0 ρ t))) (Icc 0 (2 * Real.pi)) :=
        w839050.comp (hcont.comp (continuous_circleMap 0 ρ).continuousOn fun t _ => w645889 t)
          fun t _ => (hmem _ (w645889 t)).1
      have hper : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      exact (hρ _ hγ (fun t _ => rfl) 1 (by simp only [one_smul, hper])).mp rfl
    refine ⟨c, hc.mono fun s hs => ?_⟩
    simpa [ha] using hs
  obtain ⟨M, hM⟩ := w553796 hC.1 (w727006.w793227 1 Y C hC.1).1 w234761 hφc hb
  exact ⟨M, fun y hy => by simpa using hM y hy⟩

end w439130.w705092.w057328
