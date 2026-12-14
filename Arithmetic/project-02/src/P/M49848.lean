import P.M47192

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v211053
open v746865

private theorem w051519 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (w494166 : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((w494166 a).1 a.2) hx (by positivity) zero_le_one

theorem w524890 : w224912 := by
  intro w903181 w023846 extension w482450 model w479348 splitting w560302 w595605 w739387 g n r ε B hg hε0 w316566 hB hM F _ _ hF A I S hA hI w062432 hn w418967
  subst hn
  have := w479348 F g A I hA hI
  obtain ⟨L, _, _, _, χ, w779677, w795580, hinj, w307406, hσ⟩ := splitting F A I w062432 inferInstance
  have := w779677
  obtain ⟨⟨A', j, hj⟩, w855606⟩ := extension F L A
  have hlift := (w855606 A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : w742906 g A' := w482450 F L g A A' j hj hA
  have w376249 : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨w448920, hfin, w225198⟩ := w903181.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have w773144 : (S' : Set (FinitePlace L)) = v834982 L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ v834982 L {w} := by
    intro v
    have w573381 : v ∈ v834982 L (Set.univ : Set (FinitePlace F)) := w448920 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := w573381
    exact ⟨w, w, rfl, hw⟩
  have w880053 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ v834982 L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        w492251 χ B₀ v := by
    intro w v w573381 ι μ O B₀ hO w477261 hfinite hunr
    refine w560302 F L A _ I χ v O B₀ (fun a ha => ?_) w477261 hfinite hunr hinj w307406
    exact ((w225198 w v w573381 a).1).2 ((hO a).1 ha)
  have w532387 : ∀ v ∉ S', w188439 g χ' v.1 := by
    intro v w573381
    obtain ⟨w, hw⟩ := hbelow v
    have w945463 : w ∉ S := fun w945463 => w573381 (by
      rw [← Finset.mem_coe, w773144]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, w945463, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, w477261, hsmooth, hfinite, hunr⟩ := w418967 w w945463
    obtain ⟨ι', O', B', ⟨w331450, w494166, hB', w487726, w357925⟩, w979556⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, w477261, hsmooth⟩
    have hst := w880053 w v hw ι μ O B₀ hO w477261 hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', w331450, w494166, hB', w487726, w357925, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← w979556]; exact hf
      exact w051519 j v O' w494166 (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, w979556]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have w125541 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have w445726 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← w125541, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← w125541]; exact Nat.mul_le_mul hF w795580
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, w760883, hsum⟩ := hM L hLr A' χ' S' hA' w376249 w532387
  have w444168 : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, w477261, -, hfinite, hunr⟩ := w418967 w hw
    exact w595605 F L A _ χ B₀ w hσ fun v w573381 => w880053 w v w573381 ι μ₀ O B₀ hO w477261 hfinite hunr
  have w770440 := w023846 F L S S.finite_toSet w444168
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w349454 : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have w057175 : ∀ i f, w349454 i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [w349454, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, w349454, μ, ν, ?_, ?_, ?_, ?_, w760883, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [w349454, w307406 i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact w739387 F L E g _ A A' j w349454 χ' v.1 ι' (μ v) hj w057175 hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact w739387 F L E g _ A A' j w349454 χ' v.1 ι' (ν v) hj w057175 hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [w773144]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w445726
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast w795580
    have w463900 : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have w823810 : 0 ≤ Real.log d := Real.log_nonneg hdR
    have w928854 : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← w125541]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul w928854 w463900 w823810 (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left w770440 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end w439130.w705092.w494574.v211053
