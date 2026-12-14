import P.M06605
import P.M90561
import P.M33050
import P.M76839

noncomputable section

open Set MeasureTheory NumberField
open scoped LaurentSeries ENNReal

namespace w439130.w705092

namespace w494574.v287062.v527048.w011170
open w541206 w738162.w209100.v389074 w494574.v287062.v527048.w554900
open HahnSeries (single)
open LaurentSeries (derivative)

variable {K : Type} [Field K] {k : ℕ} {x y : K⸨X⸩}

private theorem v161862 (u : K⸨X⸩) (j : ℕ) : derivative K (u ^ (j + 1)) = (j + 1 : ℕ) * u ^ j * derivative K u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, v269615, ih]
    push_cast
    ring

private theorem w160444.w326862 (h : w160444 (k + 1) x y) : (2 * k + 3 : ℕ) * (x ^ k * derivative K x / y) =
    (2 * k + 3 : ℕ) * x ^ k * y * derivative K x - 2 * x ^ (k + 1) * derivative K y := by
  have h1 : derivative K (1 : K⸨X⸩) = 0 := by simpa using v269615 (1 : K⸨X⸩) 1
  have e := congrArg (derivative K) h.eqn
  rw [map_add, h1, v161862, v161862] at e
  rw [← mul_div_assoc, div_eq_iff (w925729 h.right).1]
  push_cast at e ⊢
  linear_combination x ^ (k + 1) * e - (2 * k + 3) * x ^ k * derivative K x * h.eqn

private theorem w321036 {A : Subalgebra K K⸨X⸩} (p q a b : A) (m : ℕ) :
    (p.1 * derivative K a.1 + q.1 * derivative K b.1) ^ m ∈
      Submodule.span A (range fun c : Fin m → A => ∏ i, derivative K (c i).1) := by
  induction m with
  | zero => exact Submodule.subset_span ⟨0, by simp⟩
  | succ m ih =>
    have key : ∀ (c : A), ∀ z ∈ Submodule.span A (range fun c : Fin m → A => ∏ i, derivative K (c i).1),
        derivative K c.1 * z ∈ Submodule.span A (range fun c : Fin (m + 1) → A => ∏ i, derivative K (c i).1) := by
      intro c z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨d, rfl⟩ := hz
        exact Submodule.subset_span ⟨Fin.cons c d, by simp [Fin.prod_univ_succ]⟩
      | zero => simp
      | add _ _ _ _ h₁ h₂ => exact mul_add (derivative K c.1) _ _ ▸ add_mem h₁ h₂
      | smul r z _ h =>
        change derivative K c.1 * (r.1 * z) ∈ _
        rw [mul_left_comm]
        exact Submodule.smul_mem _ r h
    rw [pow_succ', add_mul, mul_assoc, mul_assoc]
    exact add_mem (Submodule.smul_mem _ p (key a _ ih)) (Submodule.smul_mem _ q (key b _ ih))

private theorem w160444.w005303 (h : w160444 (k + 1) x y) (O : ValuationSubring K⸨X⸩) : ∃ u ∈ ({x, y} : Set K⸨X⸩),
    O.valuation ((2 * k + 3 : ℕ) * (x ^ k * derivative K x / y)) ≤ O.valuation (derivative K u / u) := by
  have hx := (w925729 h.left).1
  have hy := (w925729 h.right).1
  have e : O.valuation y ^ 2 = O.valuation (x ^ (2 * (k + 1) + 1) + 1) := by rw [← map_pow, h.eqn]
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ O, ∃ b ∈ O, (2 * k + 3 : ℕ) * (x ^ k * derivative K x / y) =
      a * (derivative K x / x) + b * (derivative K y / y) := by
    by_cases hO : x ∈ O
    · have w598112 : y ∈ O := (O.valuation_le_one_iff y).1 <| (pow_le_one_iff two_ne_zero).1 <|
        e.trans_le ((O.valuation_le_one_iff _).2 (add_mem (pow_mem hO _) (one_mem O)))
      refine ⟨(2 * k + 3 : ℕ) * (x ^ (k + 1) * y), mul_mem (natCast_mem O _) (mul_mem (pow_mem hO _) w598112),
        -((2 : ℕ) * (x ^ (k + 1) * y)), neg_mem (mul_mem (natCast_mem O _) (mul_mem (pow_mem hO _) w598112)), ?_⟩
      rw [h.w326862]
      field_simp
      push_cast
      ring
    · have h1 : 1 < O.valuation x := not_le.1 fun h' => hO ((O.valuation_le_one_iff x).1 h')
      rw [O.valuation.map_add_eq_of_lt_left (by rw [map_one, map_pow]; exact one_lt_pow₀ h1 (by omega)), map_pow] at e
      refine ⟨(2 * k + 3 : ℕ) * (x ^ (k + 1) / y), mul_mem (natCast_mem O _) ?_, 0, zero_mem O, by field_simp; ring⟩
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hy), map_pow]
      refine le_of_pow_le_pow_left₀ two_ne_zero zero_le' ?_
      rw [e, ← pow_mul]
      exact pow_le_pow_right₀ h1.le (by omega)
  have le : ∀ c ∈ O, ∀ z, O.valuation (c * z) ≤ O.valuation z := fun c hc z =>
    (map_mul _ c z).trans_le (mul_le_of_le_one_left' ((O.valuation_le_one_iff c).2 hc))
  rw [hab]
  rcases le_total (O.valuation (derivative K x / x)) (O.valuation (derivative K y / y)) with hl | hl
  · exact ⟨y, Or.inr rfl, O.valuation.map_add_le ((le a ha _).trans hl) (le b hb _)⟩
  · exact ⟨x, Or.inl rfl, O.valuation.map_add_le (le a ha _) ((le b hb _).trans hl)⟩

private theorem v900834 {g : ℕ} (a b : Algebra.adjoin K {x, y}) (ha : a.1 = x) (hb : b.1 = y) (h : b ^ 2 = a ^ g + 1)
    (σ : K →+* ℂ) (T : ℂ) : {p : Algebra.adjoin K {x, y} →+* ℂ | p.comp (algebraMap K _) = σ ∧ p a = T}.encard ≤ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (T ^ g + 1) two_pos
  refine (encard_le_encard_of_injOn (f := fun p => p b) (t := {w, -w}) (fun p hp => ?_) fun p hp q hq e => ?_).trans
    ((encard_insert_le _ _).trans (by rw [encard_singleton]; rfl))
  · refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [← map_pow, h, map_add, map_pow, map_one, hp.2, hw]
  · ext ⟨f, hf⟩
    induction hf using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · rw [show (⟨z, _⟩ : Algebra.adjoin K {x, y}) = a from Subtype.ext (hz.trans ha.symm), hp.2, hq.2]
      · rwa [show (⟨z, _⟩ : Algebra.adjoin K {x, y}) = b from Subtype.ext (hz.trans hb.symm)]
    | algebraMap c => exact RingHom.congr_fun (hp.1.trans hq.1.symm) c
    | add u v hu w573381 h₁ h₂ =>
      change p (⟨u, hu⟩ + ⟨v, w573381⟩) = q (⟨u, hu⟩ + ⟨v, w573381⟩)
      rw [map_add, map_add, h₁, h₂]
    | mul u v hu w573381 h₁ h₂ =>
      change p (⟨u, hu⟩ * ⟨v, w573381⟩) = q (⟨u, hu⟩ * ⟨v, w573381⟩)
      rw [map_mul, map_mul, h₁, h₂]

private theorem w160444.w937716 (h : w160444 (k + 1) x y) : ∃ N : ℕ, 0 < N ∧ ∀ m, 0 < m → ∀ σ,
    w681354 m (Algebra.adjoin K {x, y}) ((algebraMap K _ (N : K)⁻¹ * (x ^ k * derivative K x / y)) ^ m) σ := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (a := 2) (w489392 (2 * k)).2.ne)
  have w595136 : (N : ℝ≥0∞) ≠ 0 := hN.ne_zero
  have hy := (w925729 h.right).1
  let a : Algebra.adjoin K {x, y} := ⟨x, Algebra.subset_adjoin (Or.inl rfl)⟩
  let b : Algebra.adjoin K {x, y} := ⟨y, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e : b ^ 2 = a ^ (2 * k + 3) + 1 := Subtype.ext h.eqn
  refine ⟨N, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 w595136), fun m hm σ => ⟨a, (algebraMap K _ (N : K)⁻¹ * a ^ k) ^ m,
    b ^ m, pow_ne_zero _ fun h0 => hy (congrArg Subtype.val h0), ?_, ?_⟩⟩
  · change y ^ m * _ = (algebraMap K _ (N : K)⁻¹ * x ^ k) ^ m * derivative K x ^ m
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  calc _ ≤ ∫⁻ T : ℂ, (N : ℝ≥0∞)⁻¹ ^ 2 * 2 * ‖T ^ (2 * k) / (T ^ (2 * k + 3) + 1)‖ₑ := lintegral_mono fun T => by
        refine le_of_eq_of_le ((tsum_congr fun p => ?_).trans (ENNReal.tsum_set_const _
          ((N : ℝ≥0∞)⁻¹ ^ 2 * ‖T ^ (2 * k) / (T ^ (2 * k + 3) + 1)‖ₑ))) ?_
        · have hc : p.1 (algebraMap K _ (N : K)⁻¹) = (N : ℂ)⁻¹ := by
            rw [← RingHom.comp_apply, p.2.1, map_inv₀, map_natCast]
          have hb : p.1 b ^ 2 = T ^ (2 * k + 3) + 1 := by rw [← map_pow, e, map_add, map_pow, map_one, p.2.2]
          rw [map_pow, map_pow, ← div_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'), ENNReal.rpow_two, map_mul, map_pow, hc, p.2.2, mul_div_assoc,
            enorm_mul, mul_pow, ← enorm_pow (T ^ k / _), div_pow, hb, ← pow_mul, mul_comm k,
            enorm_inv (Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 w595136))]
          simp [enorm_eq_nnnorm]
        · rw [mul_left_comm, ← mul_assoc]
          gcongr
          have h2 : (({p : Algebra.adjoin K {x, y} →+* ℂ | p.comp (algebraMap K _) = σ ∧ p a = T}.encard : ℕ∞) :
              ℝ≥0∞) ≤ 2 := by exact_mod_cast v900834 a b rfl rfl e σ T
          exact h2
    _ ≤ (N : ℝ≥0∞)⁻¹ ^ 2 * N := by
        rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
        gcongr
    _ ≤ 1 := by
        rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel w595136 (ENNReal.natCast_ne_top N), mul_one, ENNReal.inv_le_one]
        exact Nat.one_le_cast.2 (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 w595136))

variable [CharZero K]

private theorem w160444.w766817 (h : w160444 (k + 1) x y) (hx : x = single (-(2 : ℕ) : ℤ) 1) {c : K} (hc : c ≠ 0) (m : ℕ) :
    w183589 m (Algebra.adjoin K {x, y}) ((algebraMap K _ c * (x ^ k * derivative K x / y)) ^ m) ∧
      ((algebraMap K _ c * (x ^ k * derivative K x / y)) ^ m).coeff 0 ≠ 0 := by
  obtain ⟨hx0, hx2⟩ := w925729 h.left
  obtain ⟨hy0, w722886⟩ := w925729 h.right
  have hd : derivative K x = single (-3) (-2) := by
    rw [hx, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
    simp
  have w579870 : derivative K x ≠ 0 := hd ▸ HahnSeries.single_ne_zero (by norm_num)
  have h0 : x ^ k * derivative K x / y ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hx0) w579870) hy0
  have hc0 : algebraMap K K⸨X⸩ c ≠ 0 := (map_ne_zero _).2 hc
  have ho := HahnSeries.order_mul h0 hy0
  rw [div_mul_cancel₀ _ hy0, HahnSeries.order_mul (pow_ne_zero _ hx0) w579870, HahnSeries.order_pow, hx2, w722886,
    show (derivative K x).order = -3 from hd ▸ HahnSeries.order_single (by norm_num), nsmul_eq_mul] at ho
  have ho' : ((algebraMap K _ c * (x ^ k * derivative K x / y)) ^ m).order = 0 := by
    rw [HahnSeries.order_pow, HahnSeries.order_mul hc0 h0, w773700,
      show (x ^ k * derivative K x / y).order = 0 by push_cast at ho; omega, add_zero, smul_zero]
  refine ⟨⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_eq ho'.symm), ?_⟩, fun e =>
    pow_ne_zero m (mul_ne_zero hc0 h0) (HahnSeries.coeff_order_eq_zero.1 (by rwa [ho']))⟩
  have hxA : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inl rfl)
  have hyA : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨d, rfl⟩ : ∃ d, c = d * (2 * k + 3 : ℕ) := ⟨_, (div_mul_cancel₀ c (Nat.cast_ne_zero.2 (by omega))).symm⟩
  have key : algebraMap K _ (d * (2 * k + 3 : ℕ)) * (x ^ k * derivative K x / y) =
      algebraMap K _ (d * (2 * k + 3 : ℕ)) * x ^ k * y * derivative K x +
        algebraMap K _ (-2 * d) * x ^ (k + 1) * derivative K y := by
    rw [map_mul, map_mul, map_neg, map_ofNat, map_natCast]
    linear_combination (algebraMap K _ d) * h.w326862
  rw [key]
  exact w321036 ⟨_, mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hxA _)) hyA⟩
    ⟨_, mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hxA _)⟩ ⟨x, hxA⟩ ⟨y, hyA⟩ m

end w494574.v287062.v527048.w011170

open w494574.v287062.v527048.w011170 in
theorem w647942 : w710469 := by
  intro F _ _ g hg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hg
  obtain ⟨y, h⟩ := w992585 F (k + 1)
  generalize hx : HahnSeries.single (-(2 : ℕ) : ℤ) (1 : F) = x at h
  obtain ⟨χ, hχ⟩ := h.v779970 (one_pow 2)
  obtain ⟨χ', hχ'⟩ := h.v779970 neg_one_sq
  let a : Algebra.adjoin F {x, y} := ⟨x, Algebra.subset_adjoin (Or.inl rfl)⟩
  let b : Algebra.adjoin F {x, y} := ⟨y, Algebra.subset_adjoin (Or.inr rfl)⟩
  have hs : Function.Surjective (χ.prod χ') := fun z => by
    refine ⟨algebraMap F _ ((z.1 + z.2) / 2) + algebraMap F _ ((z.1 - z.2) / 2) * b, ?_⟩
    have h1 := (hχ b).2 rfl
    have h2 := (hχ' b).2 rfl
    ext <;> simp [h1, h2] <;> ring
  have w713276 : χ ≠ χ' := fun e => by
    have := ((hχ b).2 rfl).symm.trans (e ▸ (hχ' b).2 rfl)
    norm_num at this
  obtain ⟨N, hN, w749115⟩ := h.w937716
  refine ⟨_, ![χ, χ'], RingHom.ker (χ.prod χ'), h.w208016 hg, ?_, ?_, ⟨fun e => ?_,
    (RingHom.ker_isRadical_iff_reduced_of_surjective hs).2 inferInstance, ?_⟩, fun m hm => ?_⟩
  · rw [v973109, show (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id from funext fun _ => HahnSeries.ext rfl, image_id,
      Algebra.adjoin_eq]
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e w713276 | exact absurd e w713276.symm
  · have ha : a ∈ RingHom.ker (χ.prod χ') := Prod.ext ((hχ a).1 rfl) ((hχ' a).1 rfl)
    rw [e, Ideal.mem_bot] at ha
    exact (w925729 h.left).1 (congrArg Subtype.val ha)
  · rw [(Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.finrank_eq]
    simp
  have hη := h.w766817 hx.symm (c := (N : F)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne')) m
  have hθ := h.w766817 hx.symm (c := ((2 * k + 3 : ℕ) : F)) (Nat.cast_ne_zero.2 (2 * k + 2).succ_ne_zero) m
  refine ⟨_, _, ⟨hη.1, ⟨hη.1.1, 0, fun _ _ => by simpa only [pow_zero, one_mul] using hη.1.2⟩, hη.2, w749115 m hm⟩,
    ⟨hθ.1, ⟨hθ.1.1, 0, fun _ _ => by simpa only [pow_zero, one_mul] using hθ.1.2⟩, hθ.2, fun v O _ => ?_⟩,
    FinitePlace.hasFiniteMulSupport hθ.2⟩
  obtain ⟨u, hu, hle⟩ := h.w005303 O
  refine ⟨u, Subfield.subset_closure (Algebra.subset_adjoin hu), ?_⟩
  rw [map_pow, map_natCast]
  exact pow_le_pow_left' hle m

end w439130.w705092
