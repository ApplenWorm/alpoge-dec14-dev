module

public import P.M28332
public import P.M98843
public import P.M73415
public import P.M55677
public import P.M90468
public import P.M24581

@[expose] public section

namespace w920300.w930170.w818451

open NumberField Complex

theorem w911793 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem w828331 (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def w173630 (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def w682633 (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := w828331 H
  Fintype.ofFinite _

attribute [local instance] w173630 w682633

section w727059

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def w466687 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem w460480 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    w466687 σ⁻¹ k = starRingEnd ℂ (w466687 σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [w466687]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (w911793 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [w466687]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem w245080 (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, w466687 σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [w466687]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [w466687]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w965651 (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (w684373 ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [w684373]
  · intro ψ _ h
    simp [w684373, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end w727059

theorem w283381 {G : Type} [Group G] [Fintype G] (w731079 : w052810) (hMI : w564749)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, w780900 (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * w780900 (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * w780900 (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := w731079 G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, w780900 (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, w780900 (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, w780900 (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, w780900 (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          w780900 (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          w780900 (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, w780900 (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem w213380 {H : Type*} [Group H] (ψ : H →* ℂˣ) : w684373 ψ = 0 ∨ w684373 ψ = 1 := by
  unfold w684373
  split_ifs <;> simp

theorem w689819 {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (w076856 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w772709 (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end w920300.w930170.w818451

namespace w920300.w930170

open NumberField Complex w818451

attribute [local instance] w818451.w173630 w818451.w682633

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w131417 (hH : w632576) (hR : w590000) (w512847 : w230043)
    (w051453 : w883580.w697485) (w572634 : w986403) (w731079 : w052810) (hMI : w564749) :
    Nonempty (v478720 (w883580.w761053 M)) := by
  choose F w995398 w826622 w929030 w126738 w172889 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    w201118 hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    v335278.w701598 hR k.1 k.2
  choose w426862 w076856 w822613 w303754 w845739 using hE
  choose w110973 w148147 using w822613
  choose w879939 w613851 w308703 using w303754
  choose w473844 w686387 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    v335278.w426265 (w780900 k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := w772709 φ
  have w800715 : ∀ k (t : ℝ), Real.exp (-w473844 k) * w879939 k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have w795422 : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, w826622 k _ (by rw [w795422]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ w684373 k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-w473844 k) ≤ Real.exp (w258296 (w780900 k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := w686387 k (2 + t * I) (by rw [w795422])
      have := Complex.abs_re_le_norm (w258296 (w780900 k.1 k.2) (2 + t * I))
      have := neg_abs_le (w258296 (w780900 k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := w308703 k (2 + t * I) (by rw [w795422])
    calc Real.exp (-w473844 k) * w879939 k
        ≤ (1 * Real.exp (w258296 (w780900 k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (w613851 k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have w122429 : ∀ k, 0 < Real.exp (-w473844 k) * w879939 k := fun k => mul_pos (Real.exp_pos _) (w613851 k)
  obtain ⟨C, w819175, hCF, w650874⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |w929030 k| * |w110973 k| ≤ C) ∧
      ∀ k, (Real.exp (-w473844 k) * w879939 k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (w122429 k).le)
    have w220495 : ∀ k, |w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹ ≤
        ∑ k, (|w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|w929030 k| * |w110973 k| + (Real.exp (-w473844 k) * w879939 k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := w220495 k
      have := inv_nonneg.2 (w122429 k).le
      linarith
    · have := w220495 k
      have := mul_nonneg (abs_nonneg (w929030 k)) (abs_nonneg (w110973 k))
      linarith
  obtain ⟨B, w421561⟩ : ∃ B : ℝ, ∀ k, w126738 k ≤ B :=
    ⟨∑ k, |w126738 k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |w126738 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have w463900 : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (w684373 k.2 : ℂ) / (s - 1) + deriv (w258296 (w780900 k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => w689819 (w213380 k.2) hs
      (v335278.w795897 (w780900 k.1 k.2) hs).differentiableAt.hasDerivAt
      ((w426862 k) s) (w076856 k s (by linarith)) (w826622 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := w466687
    C := C
    B := B
    w112260 := fun k => (w995398 k).mul (w426862 k)
    w566979 := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, w943557, w739778⟩ := w112399 hH hR k.1 k.2 (F k) (w995398 k) (w826622 k) φ τ hτ
      have w713276 := w685711 hH hR w512847 w051453 w572634 k.1 k.2 (F k) (w995398 k) (w826622 k) φ τ hτ a b ha hb Ξ w943557
        w739778 s hs.ne'
      rw [w739778 s (by linarith)] at w713276
      exact mul_ne_zero (right_ne_zero_of_mul w713276) (w076856 k s (by linarith))
    w127987 := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := w172889 k s (by linarith)
      have hE := w148147 k s hs
      have hp : (1 + ‖s‖) ^ w126738 k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (w421561 k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ w126738 k := Real.rpow_nonneg (by linarith) _
      have w190203 : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|w929030 k| * (1 + ‖s‖) ^ B) * |w110973 k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) w190203)
            calc ‖F k s‖ ≤ w929030 k * (1 + ‖s‖) ^ w126738 k := hF
              _ ≤ |w929030 k| * (1 + ‖s‖) ^ w126738 k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |w929030 k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|w929030 k| * |w110973 k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) w190203
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (w800715 k t)
      exact (one_div_le w819175 (w122429 k)).2 (by rw [one_div]; exact w650874 k)
    w611589 := w460480
    w930249 := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, w466687 σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (v335278.w334899.w527790 σ hs).hasSum using 1
      change _ = w806548 σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (w684373 ψ : ℂ) / (s - 1) -
              ∑ g, w780900 (Subgroup.zpowers σ) ψ g * w806548 g s := by
        intro ψ
        have h := w845739 ⟨_, ψ⟩ s hs
        rw [w463900 ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [w245080 σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((w684373 ψ : ℂ) / (s - 1) -
              ∑ g, w780900 (Subgroup.zpowers σ) ψ g * w806548 g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (w684373 ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, w780900 (Subgroup.zpowers σ) ψ g * w806548 g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := w283381 w731079 hMI σ (fun g => w806548 g s)
        (fun x => v335278.w889552 σ x s)
      beta_reduce at h2
      rw [e1, w965651, h2]
      field_simp
      ring }⟩

end w920300.w930170
