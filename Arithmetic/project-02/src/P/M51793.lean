import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593.w679609
open Complex

variable {k d : ℕ}

private theorem w987616 {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) :
    ∃ Y : Fin k → ℂ, m = Multiset.map Y Finset.univ.val := by
  subst hm
  refine ⟨fun j => m.toList.get (j.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get <;> simp

private theorem w470111 {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) (g : ℂ → Fin k → ℂ)
    (f : Fin k → ℂ) (M D : ℝ) (hM : 1 ≤ M) (hD : 0 < D) (hg : ∀ Y ∈ m, ‖g Y‖ ≤ M)
    (he : ∀ Y ∈ m, ‖∑ a, f a * g Y a‖ ≤ 1)
    (w557112 : D ≤ ‖(Matrix.of fun a a' => (m.map fun Y => g Y a * g Y a').sum).det‖) :
    ‖f‖ ≤ k.factorial * M ^ k / Real.sqrt D := by
  obtain ⟨Y, rfl⟩ := w987616 m hm
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => g (Y j) a with hA
  have w156420 : (Matrix.of fun a a' => ((Multiset.map Y Finset.univ.val).map fun Y => g Y a * g Y a').sum) =
      A.transpose * A := by
    ext a a'
    simp [hA, Matrix.mul_apply, Finset.sum_eq_multiset_sum]
    rfl
  rw [w156420, Matrix.det_mul, Matrix.det_transpose, norm_mul] at w557112
  have hsq : Real.sqrt D ≤ ‖A.det‖ := by
    rw [Real.sqrt_le_left]
    · nlinarith [norm_nonneg A.det]
    · exact norm_nonneg _
  have w616991 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set e : Fin k → ℂ := A.mulVec f with w681963
  have w652731 : A.cramer e = A.det • f := by
    rw [Matrix.cramer_eq_adjugate_mulVec, w681963, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hentry : ∀ a i j, ‖A.updateCol a e i j‖ ≤ M := by
    intro a i j
    rw [Matrix.updateCol_apply]
    split_ifs
    · have := he (Y i) (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _)))
      simp only [w681963, Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
      calc _ = ‖∑ a, f a * g (Y i) a‖ := by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        _ ≤ 1 := this
        _ ≤ M := hM
    · exact (norm_le_pi_norm (g (Y i)) j).trans (hg _ (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hdl : ‖(A.updateCol a e).det‖ ≤ k.factorial * M ^ k := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := A.updateCol a e) (x := M)
      (by intro i j; simpa using hentry a i j)
    simpa [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] using this
  have w741467 : A.det * f a = (A.updateCol a e).det := by
    rw [← Matrix.cramer_apply, w652731]; simp
  rw [le_div_iff₀ w616991]
  calc ‖f a‖ * Real.sqrt D ≤ ‖f a‖ * ‖A.det‖ := by gcongr
    _ = ‖(A.updateCol a e).det‖ := by rw [← w741467, norm_mul, mul_comm]
    _ ≤ _ := hdl

private theorem w626707 (w972456 : w734492) (hk : 0 < k) (u : ℂ → w209440 k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (T₀ : ℂ) (hsep : ((u 0).F T₀).Separable)
    (hb : ∀ Y, ((u 0).F T₀).IsRoot Y → ContinuousAt b (0, T₀, Y)) :
    ∃ M, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ Y, ((u z.1).F z.2).IsRoot Y → ‖b (z.1, z.2, Y)‖ ≤ M := by
  obtain ⟨hcov, -, -⟩ := w972456 k d hk
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u 0, T₀) hsep
  classical
  let G : _ → w209440 k d × ℂ → ℂ := fun i y => if h : y ∈ U then (H.symm (⟨y, h⟩, i)).1.1.2 else 0
  have w589654 : ∀ y (hy : y ∈ U) Y, (y.1.F y.2).IsRoot Y → ∃ i, G i y = Y := by
    intro y hy Y hY
    let z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨(y, Y), hY⟩
    have hz : z ∈ (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hy
    refine ⟨(H ⟨z, hz⟩).2, ?_⟩
    have hq : ((⟨y, hy⟩ : U), (H ⟨z, hz⟩).2) = H ⟨z, hz⟩ := Prod.ext (Subtype.ext (by rw [hH])) rfl
    simp only [G, hq, Homeomorph.symm_apply_apply, z]
    simp [hy]
  have w767837 : ∀ i, ContinuousAt (G i) (u 0, T₀) := by
    intro i
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hxU)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun y : U => (H.symm (y, i)).1.1.2 by fun_prop).congr ?_
    intro y
    simp [G, y.2]
  have w860779 : ∀ i, ((u 0).F T₀).IsRoot (G i (u 0, T₀)) := by
    intro i
    have h1 := (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.2
    have h2 : (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.1.1 = (u 0, T₀) := by
      have := hH (H.symm (⟨(u 0, T₀), hxU⟩, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    simp only [G, hxU, ↓reduceDIte]
    rw [h2] at h1
    exact h1
  have hfin : Finite ((fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u 0, T₀)}) := by
    have w713276 : (u 0).F T₀ ≠ 0 := hsep.ne_zero
    have hrf : Set.Finite {Y | ((u 0).F T₀).IsRoot Y} := Polynomial.finite_setOfPred_isRoot w713276
    have := hrf.to_subtype
    refine Finite.of_injective (β := {Y | ((u 0).F T₀).IsRoot Y})
      (fun i => ⟨i.1.1.2, by
        have h := i.1.2
        have he : i.1.1.1 = (u 0, T₀) := i.2
        rw [he] at h; exact h⟩) ?_
    intro i j hij
    have hi : i.1.1.1 = (u 0, T₀) := i.2
    have hj : j.1.1.1 = (u 0, T₀) := j.2
    have h2 : i.1.1.2 = j.1.1.2 := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext (Prod.ext (hi.trans hj.symm) h2))
  have := Fintype.ofFinite ((fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
    {(u 0, T₀)})
  refine ⟨∑ i, (‖b (0, T₀, G i (u 0, T₀))‖ + 1), ?_⟩
  have w689599 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
    (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
  have w918482 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), (u z.1, z.2) ∈ U := w689599.preimage_mem_nhds (hU.mem_nhds hxU)
  have w264725 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ i, ‖b (z.1, z.2, G i (u z.1, z.2))‖ < ‖b (0, T₀, G i (u 0, T₀))‖ + 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun z : ℂ × ℂ => b (z.1, z.2, G i (u z.1, z.2))) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => (z.1, z.2, G i (u z.1, z.2))) (0, T₀) :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk (ContinuousAt.comp (g := G i) (f := fun z : ℂ × ℂ => (u z.1, z.2)) (w767837 i) w689599))
      exact ContinuousAt.comp (g := b) (hb _ (w860779 i)) h1
    exact hc.norm.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [w918482, w264725] with z hz hz' Y hY
  obtain ⟨i, rfl⟩ := w589654 _ hz Y hY
  refine (hz' i).le.trans ?_
  exact Finset.single_le_sum (f := fun i => ‖b (0, T₀, G i (u 0, T₀))‖ + 1)
    (fun j _ => by positivity) (Finset.mem_univ i)

private theorem w477305 : Continuous fun p : (Fin d → ℂ) × ℂ => (v730958 p.1).eval p.2 := by
  simp only [v730958, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  fun_prop

private theorem w138364 (w972456 : w734492) (hk : 0 < k) (u : ℂ → w209440 k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (K : Set ℂ) (hK : IsCompact K)
    (w771277 : ∀ T ∈ K, ((u 0).F T).Separable ∧ (v730958 (u 0).2).eval T ≠ 0)
    (hb : ∀ z ∈ (u 0).w482450 univ, ContinuousAt b (0, z)) :
    ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ K, ((u s).F T).Separable ∧
      m ≤ ‖(v730958 (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ S,
      ((u s).F T).Separable ∧ m ≤ ‖(v730958 (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M)
    ⟨0, 1, one_pos, Filter.Eventually.of_forall fun _ T hT => absurd hT (Set.notMem_empty T)⟩ ?_ ?_ ?_
  · rintro S S' w497543 ⟨M, m, hm, h⟩
    exact ⟨M, m, hm, h.mono fun s hs T hT => hs T (w497543 hT)⟩
  · rintro S S' ⟨M, m, hm, h⟩ ⟨M', m', hm', h'⟩
    refine ⟨max M M', min m m', lt_min hm hm', ?_⟩
    filter_upwards [h, h'] with s hs hs' T hT
    rcases hT with hT | hT
    · obtain ⟨h1, h2, h3⟩ := hs T hT
      exact ⟨h1, (min_le_left _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hs' T hT
      exact ⟨h1, (min_le_right _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_right _ _)⟩
  · intro T₀ hT₀
    obtain ⟨w817126, w776291⟩ := w771277 T₀ hT₀
    obtain ⟨M, hM⟩ := w626707 w972456 hk u hu b T₀ w817126 fun Y hY => hb (T₀, Y) ⟨trivial, w817126, hY⟩
    have w689599 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
    have w905296 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ((u z.1).F z.2).Separable :=
      w689599.preimage_mem_nhds ((w972456 k d hk).2.1.mem_nhds w817126)
    have w295639 : ContinuousAt (fun z : ℂ × ℂ => (v730958 (u z.1).2).eval z.2) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => ((u z.1).2, z.2)) (0, T₀) :=
        (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst)).prodMk
          continuousAt_snd
      exact ContinuousAt.comp (g := fun p : (Fin d → ℂ) × ℂ => (v730958 p.1).eval p.2)
        w477305.continuousAt h1
    have hpos : 0 < ‖(v730958 (u 0).2).eval T₀‖ / 2 := by positivity
    have w814636 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ‖(v730958 (u 0).2).eval T₀‖ / 2 < ‖(v730958 (u z.1).2).eval z.2‖ :=
      w295639.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr w776291]))
    have w264725 := (hM.and (w905296.and w814636))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at w264725
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := w264725
    refine ⟨{T | pb T}, mem_nhdsWithin_of_mem_nhds hpb, M, _, hpos, ?_⟩
    filter_upwards [hpa] with s hs T hT
    obtain ⟨h1, h2, h3⟩ := hp hs hT
    exact ⟨h2, h3.le, h1⟩

private theorem w231442 (w972456 : w734492) (hk : 0 < k) (u : w209440 k d) (T : ℂ) :
    Multiset.card (u.F T).roots = k := by
  have h := ((w972456 k d hk).2.2 u).1 T
  exact IsAlgClosed.card_roots_eq_natDegree.trans h.2

theorem w076798 (w972456 : w734492) (w387973 : w712526) (u : ℂ → w209440 k d)
    (B : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) (hk : 0 < k) (hu : ContinuousAt u 0) (hframe : w209440.w012146 u B b)
    (ρ₀ : ℝ) (w150613 : 0 < ρ₀)
    (hiso : ∀ T ∈ closedBall B ρ₀, T ≠ B → ((u 0).F T).Separable ∧ (v730958 (u 0).2).eval T ≠ 0)
    (O : Set ℂ) (hO : IsOpen O) (w868228 : B ∈ O) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ball B ρ ⊆ O ∧ ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e : ℂ × ℂ → ℂ, (u s).w767388 →
      (∀ z ∈ (u s).w482450 O, ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[(u s).w482450 univ] z, e z' = e z) →
      ∀ z ∈ (u s).w482450 (ball B ρ), ∀ z' ∈ (u s).w482450 (ball B ρ), z'.1 = z.1 →
        ‖e z' - e z‖ ≤ C * ‖b (s, z') - b (s, z)‖ := by
  obtain ⟨χ, w298630, w549795, w000881⟩ := hframe
  set c₀ := ‖χ (0, B)‖ / 2 with hc₀
  have w690171 : 0 < c₀ := by have := norm_pos_iff.mpr w549795; positivity
  have w367533 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, B), c₀ < ‖χ p‖ :=
    w298630.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr w549795]))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at w367533
  obtain ⟨pa, hpa, pb, hpb, w018146⟩ := w367533
  obtain ⟨ε, hε, w567088⟩ := Metric.mem_nhds_iff.mp hpb
  obtain ⟨ε', hε', w838482⟩ := Metric.isOpen_iff.mp hO B w868228
  set r := min (min ε ε') (min ρ₀ 1) with hr
  have w967578 : 0 < r := lt_min (lt_min hε hε') (lt_min w150613 one_pos)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have w475940 : r ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have w356640 : r ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := r / 4 with hρ
  have w083854 : 0 < ρ := by positivity
  have w971556 : ball B (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans w838482
  have hb₀ : ∀ z ∈ (u 0).w482450 univ, ContinuousAt b (0, z) := fun z hz => (w000881.self_of_nhds.1 z hz).continuousAt
  have w341966 : ∀ T ∈ sphere B ρ, ((u 0).F T).Separable ∧ (v730958 (u 0).2).eval T ≠ 0 := by
    intro T hT
    refine hiso T (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hT) ?_
    rintro rfl
    simp at hT
    exact w083854.ne hT
  obtain ⟨M, m, hm, hK⟩ := w138364 w972456 hk u hu b _ (isCompact_sphere B ρ) w341966 hb₀
  set M₁ := max M 1
  set D := m * c₀ ^ 2
  have hD : 0 < D := by positivity
  set w201609 := (k.factorial : ℝ) * M₁ ^ k / Real.sqrt D
  have hCf : 0 ≤ w201609 := by positivity
  refine ⟨ρ, w083854, k * w201609 + 1, by positivity, (ball_subset_ball (by linarith)).trans w971556, ?_⟩
  filter_upwards [w000881, hK, hpa] with s ⟨w826056, ⟨w801339, hMb⟩, w557112⟩ w825584 hχs e w926297 he z hz z' hz' w583515
  have w609005 : ∀ T ∈ ball B (r / 2), c₀ < ‖χ (s, T)‖ := fun T hT =>
    w018146 hχs (w567088 (ball_subset_ball (by linarith) hT))
  obtain ⟨f, hfd, hfe⟩ := w387973 k d (u s) (ball B (r / 2)) (fun z => b (s, z)) e (c₀ ^ 2) (max w801339 1) hk
    isOpen_ball (by positivity) w926297
    (fun z hz => ⟨(w826056 z ⟨trivial, hz.2⟩).comp (analyticAt_const.prod analyticAt_id),
      (hMb z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).trans (le_max_left _ _),
      (he z ⟨w971556 hz.1, hz.2⟩).1.trans (le_max_right _ _), (he z ⟨w971556 hz.1, hz.2⟩).2⟩)
    (fun T hT hsep => by
      rw [w557112 T hsep, norm_mul, norm_pow, mul_comm]
      gcongr
      exact (w609005 T hT).le)
  have w596599 : ∀ T ∈ sphere B ρ, ‖f T‖ ≤ w201609 := by
    intro T hT
    obtain ⟨w582318, w459353, w108647⟩ := w825584 T hT
    have w789912 : T ∈ ball B (r / 2) := sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hT
    refine w470111 ((u s).F T).roots (w231442 w972456 hk (u s) T) (fun Y => b (s, T, Y)) (f T) M₁ D
      (le_max_right _ _) hD (fun Y hY => (w108647 Y (isRoot_of_mem_roots hY)).trans (le_max_left _ _)) ?_ ?_
    · intro Y hY
      have hY' : ((u s).F T).IsRoot Y := isRoot_of_mem_roots hY
      have hz : ((T, Y) : ℂ × ℂ) ∈ (u s).w482450 (ball B (r / 2)) := ⟨w789912, w582318, hY'⟩
      have w490566 : ((T, Y) : ℂ × ℂ) ∈ (u s).w482450 O := ⟨w971556 w789912, w582318, hY'⟩
      have h1 := hfe (T, Y) hz
      have h2 := (he _ w490566).1
      rw [h1] at h2
      exact h2
    · have h3 := w557112 T w582318
      refine le_of_le_of_eq ?_ (congrArg norm h3).symm
      rw [norm_mul, norm_pow]
      exact mul_le_mul w459353 (pow_le_pow_left₀ w690171.le (w609005 T w789912).le 2) (by positivity) (norm_nonneg _)
  have hfb : ∀ T ∈ closedBall B ρ, ‖f T‖ ≤ w201609 := by
    intro T hT
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ ?_ (by rwa [closure_ball B w083854.ne'])
    · refine DifferentiableOn.diffContOnCl (hfd.mono ?_)
      rw [closure_ball B w083854.ne']
      exact closedBall_subset_ball (by linarith)
    · rwa [frontier_ball B w083854.ne']
  have w948327 := hfe z' ⟨ball_subset_ball (by linarith) hz'.1, hz'.2⟩
  have w629826 := hfe z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  rw [w948327, w629826, w583515, ← Finset.sum_sub_distrib]
  have hfz := hfb z.1 (ball_subset_closedBall hz.1)
  calc ‖∑ a, (f z.1 a * b (s, z') a - f z.1 a * b (s, z) a)‖
      ≤ ∑ a : Fin k, w201609 * ‖b (s, z') - b (s, z)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (f z.1) a).trans hfz)
          (norm_le_pi_norm (b (s, z') - b (s, z)) a) (norm_nonneg _) hCf
    _ = k * w201609 * ‖b (s, z') - b (s, z)‖ := by simp [mul_assoc]
    _ ≤ (k * w201609 + 1) * ‖b (s, z') - b (s, z)‖ := by gcongr; linarith

end w439130.w705092.w823593.w679609
