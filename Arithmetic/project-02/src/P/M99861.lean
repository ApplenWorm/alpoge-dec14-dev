import P.M49747

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace w439130.w705092.w738162
open w541206 w541206.v476208

variable {E : Type} [Field E]

private def w084059 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma w740527 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (w084059 σ f).coeff n = σ (f.coeff n) := rfl

private lemma w922897 (σ : E →+* ℂ) : Function.Injective (w084059 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [w740527] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma w761030 (σ : E →+* ℂ) (e : E) :
    w084059 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, w740527]

private lemma w670927 {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma w774893 (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (w084059 σ f) = w084059 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, w740527]

private lemma w545038 (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : w371391 k y) : w371391 k (w084059 σ y) :=
  ⟨by simp [w740527, hy.1], fun n hn => by simp [w740527, hy.2 n hn]⟩

private lemma w805858 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, w084059 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : w084059 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [w761030]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma w779079 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (w998590 : ∀ f, v804745 {a | ‖a‖ ≤ 1} f → f ∈ B)
    (w330560 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : w496447 R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : w084059 σ f ∈ B := by
  obtain ⟨-, -, -, -, w072924, w925840, hint⟩ := hp
  have hy : w084059 σ y ∈ B := w998590 _ fun n => w072924 n
  have hz : w084059 σ z ∈ B := w998590 _ fun n => w925840 n
  have w310462 : ∀ x ∈ Algebra.adjoin E {y}, w084059 σ x ∈ B := fun x hx =>
    w805858 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have w634803 : ∀ x ∈ Algebra.adjoin E {y, z}, w084059 σ x ∈ B := fun x hx =>
    w805858 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine w330560 _ ?_ ⟨w084059 σ c, w310462 c hc,
    fun h0 => hc0 (w922897 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact w634803 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((w084059 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => w310462 x.1 x.2))
    (w084059 σ) (by ext x; rfl) hfi

private lemma w369204 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, w084059 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨w084059 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨w084059 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨w084059 σ f, hmem f hf⟩ = e' ⟨w084059 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨w084059 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (w761030 σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx w318286 =>
    have hsum : (⟨w084059 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨w084059 σ x, hmem x hx⟩ + ⟨w084059 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, w318286]
  | mul x x' hx hx' ihx w318286 =>
    have w728137 : (⟨w084059 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨w084059 σ x, hmem x hx⟩ * ⟨w084059 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [w728137, map_mul, map_mul, ihx, w318286]

private lemma w402758 {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hι : ∀ a : A, w084059 σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    w084059 σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have w513829 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, w513829, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← w774893]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have w239453 : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [w239453, map_mul]
    exact B.mul_mem (hι r) hx

private lemma w273243 {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have w304552 : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), w304552] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem w126595 : w185995 := by
  intro pull convergent w104849 w453110 F E _ _ _ g m A σ ι μ η hg hm w473837 hdisc w618899 w749115
  obtain ⟨Ψ, J, y, z, hΨ, hchain, w107972, w286148⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg w473837 hdisc
  obtain ⟨B, ev, w998590, w330560, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, w749115⟩ := w749115
  have w630588 : w496447 (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have w573381 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact w573381 ▸ w286148
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), w084059 σ f ∈ B :=
    fun f hf => w779079 σ B w998590 w330560 w630588 hf
  have hι : ∀ x : A, w084059 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((w084059 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨w084059 σ (ι x), hι x⟩ := fun _ _ => rfl
  have w394962 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨w084059 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change w084059 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, w670927, w761030]
    show ev s ⟨w084059 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have w455757 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have w763468 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨w084059 σ f, hR f hf⟩ = ev s' ⟨w084059 σ f, hR f hf⟩ := by
      intro f hf
      refine w369204 σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine w104849 (2 * g) (w084059 σ y) (w084059 σ z) s s' (ev s ⟨_, hR y w630588.1⟩)
      (ev s ⟨_, hR z w630588.2.1⟩) (w545038 σ w630588.2.2.1) (w545038 σ w630588.2.2.2.1)
      (fun n => w630588.2.2.2.2.1 n) (fun n => w630588.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y w630588.1⟩).1 t (w455757 hs), (hB ⟨_, hR z w630588.2.1⟩).1 t (w455757 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [w763468 y w630588.1]
        exact (hB ⟨_, hR y w630588.1⟩).1 t (w455757 hs')
      · rw [w763468 z w630588.2.1]
        exact (hB ⟨_, hR z w630588.2.1⟩).1 t (w455757 hs')
  obtain ⟨φ', w879187, w905622⟩ := (hB ⟨w084059 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have w968940 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (w905622 s hs).deriv
  have hH : w084059 σ (Ψ η * J ^ m) ∈ B :=
    w402758 σ B hderiv ι hι Ψ J hΨ hchain m w618899.2
  let H : B := ⟨_, hH⟩
  have w198626 : (⟨w084059 σ (ι b), hι b⟩ : B) * H = ⟨w084059 σ (ι a), hι a⟩ * φ' ^ m := by
    have w728137 : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change w084059 σ (ι b) * w084059 σ (Ψ η * J ^ m) = w084059 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [w879187, ← hΨ a, ← hΨ b, w774893, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, w728137]
  have w224255 : (⟨w084059 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := w922897 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have w512847 := (hB ⟨w084059 σ (ι b), hι b⟩).2.2.1 w224255
  obtain ⟨w666126, w152520⟩ := w107972 m η w618899.1
  have w747530 := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [w666126 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have w167635 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨w084059 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs w862527
    have w055743 : ev s ⟨w084059 σ (ι b), hι b⟩ ≠ 0 := fun h0 => w862527 ⟨w455757 hs, h0⟩
    have w828328 := congrArg (ev s) w198626
    simp only [map_mul, map_pow] at w828328
    have hHs : ev s H = ev s ⟨w084059 σ (ι a), hι a⟩ / ev s ⟨w084059 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff w055743, mul_comm]
      exact w828328
    have w304552 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, w968940 s (w455757 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, w304552, ENNReal.rpow_two]
    rfl
  have w277265 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (w905622 s (w455757 hs)).differentiableAt.differentiableWithinAt
  have w654044 : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (w455757 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have w376249 : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, w394962 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective w376249 (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have w721042 : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (w453110.2 ϕ G U hUopen w277265 w654044).trans ((lintegral_mono hsum).trans w749115)
  have w850081 := w453110.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (w747530.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (w512847.ae_notMem volume)] with s hs w862527
    exact w167635 s hs w862527
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ w152520
  rw [hball, h0] at w850081
  exact w273243 hm (w850081.trans w721042)

end w439130.w705092.w738162
