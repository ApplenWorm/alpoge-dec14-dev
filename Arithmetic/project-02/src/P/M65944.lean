import P.M40474
import P.M35350
import P.M52525
import P.M31113
import P.M89165

noncomputable section
namespace w439130.Flat
namespace w224371
open NumberField IsDedekindDomain Module MvPolynomial w439130.v896959 w439130.w906888
open w439130.w906888.w042895.v999155 (w422681)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w468351 (hB : w890842) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      w168457 u ≤ w422681 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * w422681 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ w640820 F := (w439130.w906888.w042895.v999155.w570291 F).2.1
  have w280082 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 w280082
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 w280082
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with w467053
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have w038255 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, w421000, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, w560246, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 w421000
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have w974735 : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * w640820 F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * w640820 F * t := by nlinarith
  have w317100 : Real.log (3 * w640820 F * t) = w422681 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', w467053, Real.log_rpow hN, w439130.w906888.w042895.v999155.w422681]
    ring
  have hh : house (u : F) ≤ 3 * w640820 F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := w974735 (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have w217862 : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 w560246
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 w217862
  have w108786 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact w108786 (by rw [hm, Ideal.mul_bot])
  have w194011 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, w317100 ▸ w439130.w906888.w042895.v999155.w334696.w871439 u hB1 w974735, w194011, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := w439130.w906888.w042895.v999155.w334696.w219872 u w974735
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * w640820 F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * w640820 F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 w194011) hm'
    _ = finrank ℚ F * w422681 F := by rw [Real.log_pow, w439130.w906888.w042895.v999155.w422681]

theorem w757398 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * w370835 x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact w439130.w906888.w042895.v999155.w226634.v934052 x hx

theorem w308159 (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem w535586 (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * w370835 Δ + (finrank ℚ F * w370835 Θ + ∑ w ∈ S, (e w : ℝ) * v296260 w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have w094430 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (w308159 Δ hΔ).ne' (mul_pos (w308159 Θ hΘ) w094430).ne',
    Real.log_mul (w308159 Θ hΘ).ne' w094430.ne', w757398 Δ hΔ, w757398 Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem w173943 {n k : ℕ} {ι κ Φ Ψ : Type} (c : v748001 F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - v121985 v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end w224371

open NumberField IsDedekindDomain Module MvPolynomial w439130.v896959 w439130.w906888
open w439130.w906888.w042895.v999155 (w422681)

open w224371 in
theorem w719464 : w224371 := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ w157548
  classical
  have hC := w439130.w906888.w042895.v999155.w570291 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ w640820 F := hC.2.1
  have w005232 : 0 ≤ w422681 F := by
    unfold w439130.w906888.w042895.v999155.w422681; exact Real.log_nonneg (by linarith)
  have w443393 : 0 ≤ w168457 Δ := Real.log_nonneg (le_max_left _ _)
  have w036753 : w422681 F + w168457 Δ ≤ c.θ / 4 := by
    unfold w439130.w906888.w042895.v999155.w422681; linarith
  have w965683 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := w173943 c
  have w053680 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v w573381 => w843700 S' e w573381 (hΛ _)
  choose! ε w316566 hε2 w208376 using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := w052078 S' e ε w316566 hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have w882262 : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact w882262 Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact w882262 Θ hΘ
  obtain ⟨U, m, w416294, w262958, w848529, w930454, hm0, _⟩ := w468351 hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact w882262 Δ hΔ
  obtain ⟨M, m₂, w646646, w426712, _, w790064, _, _⟩ := w468351 hB _ hI₂
  have w344011 : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (w426712 ▸ Ideal.mul_le_left)
  have w612980 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (w262958 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have w617831 : Δ ∣ U := Ideal.mem_span_singleton.1 w612980
  have w779513 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) w344011)
  have w866715 := w535586 S' e hΔ hΘ
  have w300485 := w439130.w906888.w042895.v999155.w091134 F Δ Δ hΔ hΔ
  have w675225 := w439130.w906888.w042895.v999155.w091134 F Θ Θ hΘ hΘ
  have w120466 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * w370835 U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← w757398 U w416294, w262958, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have w180211 : ∑ w ∈ S', (e w : ℝ) * v296260 w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * v296260 w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * v296260 w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (w749115 w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg w053680 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (w749115 w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have w155762 : w370835 Δ ≤ w168457 Δ := w300485.2.1
  refine ⟨U, M, w416294, w646646, w617831, w779513, ?_, w848529, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * w168457 Δ) + finrank ℚ F * w422681 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (w308159 Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, w757398 Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * w422681 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * w168457 Δ + w422681 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ w168457 Δ + w370835 Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, w866715]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - v121985 v (aeval c.z (c.Λ (c.fin v)))) * v296260 v ≤
        ∑ w ∈ S', (e w : ℝ) * v296260 w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (w749115 v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [w300485.1]
  ·
    have w105389 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans w157548
    choose θ' w425588 using w105389
    have w036682 : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, w262958]; ring
    have w775804 : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, w036682]; exact Ideal.mul_mem_mul w344011 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact w775804 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have w500740 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v w573381 ψ hψ
      have w651042 : v ∈ c.S := w053680 w573381
      have w000881 : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ w573381
        exact (Finset.mem_filter.1 hv').2
      have w974735 : v121985 v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have w624881 : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (v121985 v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [w974735]; exact c.finite v w651042 ψ hψ
      obtain ⟨π, hπ, w620608⟩ := Ideal.mem_span_singleton_mul.1 (w208376 v w573381 _ w624881)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [w425588 (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * w620608
      rw [this]
      exact w775804 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v w573381 => ?_
            rw [(Finset.mem_filter.1 w573381).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [w425588 (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have w085800 : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((w779513.mul_right _).mul_right _).mul_right _
    have w522160 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v w573381 => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 w573381
      exact w500740 v hv1 ψ hψ
    have w393156 : Δ * U ≠ 0 := mul_ne_zero hΔ w416294
    choose cf hcf using fun f => hR F (B f) (Δ * U) w393156
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (w085800 f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ w640820 F * Real.exp (w168457 Δ + w168457 U) := by
        have w817497 : 0 ≤ w168457 U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg w443393 w817497)
        nlinarith
      have w618899 : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          w640820 F * Real.exp (w168457 Δ + w168457 U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (w439130.w906888.w042895.v999155.w334696.w863370 w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((w439130.w906888.w042895.w732037 F Δ U).1)
      have h1 := w439130.w906888.w042895.v999155.w334696.w871439 _ hb1 w618899
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (w640820 F) ≤ w422681 F := by
        unfold w439130.w906888.w042895.v999155.w422681
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (w522160 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end w439130.Flat
