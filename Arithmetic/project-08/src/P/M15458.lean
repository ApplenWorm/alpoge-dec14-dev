module

public import P.M42927

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open w387988.w737516


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w822595 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have w333658 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (w592244 hvw hz.le).1
  have h2 := (w592244 hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have w713276 : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using w333658
  exact w224581 h1 h2 (mul_inv_cancel₀ w713276)

private lemma w246253 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ w698702 v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have w713276 : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : w698702 v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log w713276, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma w747407 {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ w698702 v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma w361012 (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases w516914 : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := w516914
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, w350689⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact w350689 ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using w516914⟩

end Main

theorem w952161 : w138758 := by
  intro hInt hInj w577631 F L _ _ _ _ _ _ W p e S v w hΔ hp w729210 he hS hvw w472134 hj w157548
  have w701094 : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have w725841 : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have w649127 : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have w121591 : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have w325754 : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have w270337 : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have w431484 : (W.baseChange L).Δ ≠ 0 := by rw [w701094]; exact (map_ne_zero _).mpr hΔ
  have w258551 : w.valuation L (6 * p : L) = 1 := by
    have := w822595 hvw w472134
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using w431484
  have w173450 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := w246253 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := w331928 w w258551
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z w922698 w260390 a ha
      have hlt := (w592244 hvw w922698).2 (lt_of_le_of_ne w922698 w260390)
      rw [ha, map_mul, map_mul, ← w701094, mul_comm]
      simpa using w596403 hD0 hlt
    rcases he with rfl | rfl
    · left
      have w922698 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ w173450 ?_
        have := w805026 v 1728
        exact_mod_cast this
      have w260390 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply w157548
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have w695307 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq w695307] at h1
          exact h1
        exact_mod_cast w747407 this
      have w911673 := hstrict _ w922698 w260390 (W.c₆ ^ 2) (by field_simp)
      have w458281 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [w649127, ← map_pow]; exact w911673
      refine ⟨w458281, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact w458281),
        map_mul, h1728,
        one_mul]
    · right
      have w260390 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply w157548
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have w695307 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq w695307] at h1
          exact h1
        exact_mod_cast w747407 this
      have h4 := hstrict _ w173450 w260390 (W.c₄ ^ 3) (by field_simp)
      have w110434 : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [w725841, ← map_pow]; exact h4
      refine ⟨w110434, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact w110434),
        map_mul, h1728, one_mul]
  have w509449 : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have w472461 : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨w166385 w hInt hInj _ w431484 hp w729210 w258551 hcases h hR,
      w954242 w hInt hInj _ w431484 hp w729210 w258551 w509449 h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨w394176, w597710, w781985, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with w134855
  have w557793 : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨w713293, w675721⟩ := w472461 w394176 w597710 w781985 hpS
  obtain ⟨-, w764872⟩ := w557793 _ 6 (by norm_num) w713293
  obtain ⟨-, w108215⟩ := w557793 _ 4 (by norm_num) w675721
  push_cast at w764872 w108215
  set c : ℤ := -(WithZero.log (w.valuation L (12 * w394176 + (W.baseChange L).b₂)) / 2) with w839225
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : w698702 v W.Δ ≠ 0 := fun h0 => w157548 (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (w592244 hvw hlt.le).2 hlt
      rw [← w701094] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (w592244 hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← w701094] at this
      rw [← w134855, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have w845218 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have w462016 : w698702 w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have w462571 : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := w472461 x y h hR
    obtain ⟨w966046, w949492⟩ := w557793 _ 6 (by norm_num) hX
    obtain ⟨w597482, w746639⟩ := w557793 _ 4 (by norm_num) hY
    push_cast at w949492 w746639
    exact ⟨w966046, w462571 _ _ w966046 (by omega), w597482, w462571 _ _ w597482 (by omega)⟩
  have w441559 : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, w108992⟩ := w361012 e w441559 (show (12 * c : ℤ) ≠ 0 by omega)
  have w579870 : 0 < e ^ a := pow_pos (by omega) a
  have w672845 : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := w331928 w w258551
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ w698702 w (algebraMap F L W.Δ) := by
    rw [← w701094]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (w698702 v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast w157548)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast w157548)
  obtain ⟨σ, ζ, hσ, w052822, hprim, w409011⟩ :=
    w577631 F L v w (e ^ a) W.Δ ϖ hvw w579870 w672845 hΔ hdk hcop w462016
  have hζ := (w053852 w w579870 w052822 hprim 0).1
  have w432456 := w053852 w w579870 w052822 hprim

  have w522437 : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨w966046, w221785, -, -⟩ := hXY w394176 w597710 w781985 hpS
    have key := w111657 w hσ w845218 hζ w409011 1 (2 * c) _ w966046 w221785
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [w522437]
      intro w957186
      apply w108992
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul w957186 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul w957186 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (w432456 (2 * c)).2.2 hnd
    obtain ⟨w862942, w428092⟩ : ∃ w862942 : (W.baseChange L).toAffine.Nonsingular (σ w394176) (σ w597710),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some w394176 w597710 w781985) =
          Affine.Point.some (σ w394176) (σ w597710) w862942 := ⟨_, Affine.Point.map_some _ w781985⟩
    rw [w428092, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ w394176 = w394176 := by simpa using congrFun heq 0
    have w938694 : (σ ^ 1) (12 * w394176 + (W.baseChange L).b₂) = 12 * w394176 + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, w121591, AlgEquiv.commutes, map_ofNat]
    rw [w938694, Nat.cast_one, one_mul] at key
    have e1 : 12 * w394176 + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * w394176 + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * w394176 + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨w966046, w221785, w597482, w082042⟩ := hXY x y h hR
      have kX := w111657 w hσ w845218 hζ w409011 e (2 * c) _ w966046 w221785
      have kY := w111657 w hσ w845218 hζ w409011 e (3 * c) _ w597482 w082042
      obtain ⟨w862942, w428092⟩ : ∃ w862942 : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) w862942 := ⟨_, Affine.Point.map_some _ h⟩
      have w048664 : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) w862942 :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← w428092, ← map_nsmul, hR, map_zero]
      rw [w428092, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices w040810 : (σ ^ e) x = x by rw [w040810]
      have w886642 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, w121591, AlgEquiv.commutes, map_ofNat]
      have w115762 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, w325754, w270337, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [w886642] at kX
      rw [w115762] at kY
      have w810115 := (w472461 x y h hR).1
      have w660755 := (w472461 x y h hR).2
      have w966233 : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using w966046
      rcases he with rfl | rfl
      ·
        have w718337 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have w084204 : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have w780940 : (2 : ℤ) ^ a ∣ 4 * c := w718337.dvd_of_dvd_mul_right w084204
        have w288416 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun w911673 => w108992 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul w911673 (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (w432456 _).2.1 (by rw [w522437]; push_cast; convert w780940 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (w432456 _).2.1 (by rw [w522437]; exact_mod_cast hda)
        have w911673 : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (w432456 _).2.2 (by rw [w522437]; exact_mod_cast w288416)
        have w722820 : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, w911673, one_mul] at h12
          exact h12
        have w766565 := w490472 w w966046 kX hX1
        have w234395 := w490472 w w597482 kY w722820
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ w862942 h' w431484 hp w258551 w509449 w048664 hR' ?_ ?_).1
        · have w694113 : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := w646796 w766565 6 (by norm_num)
          rw [← map_pow, ← map_pow, w810115] at hlt
          rw [w694113]
          exact hlt
        · have w694113 : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := w646796 w234395 4 (by norm_num)
          rw [← map_pow, ← map_pow, w660755] at hlt
          rw [w694113]
          exact hlt
      ·
        have w872204 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have w084204 : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have w999239 : (3 : ℤ) ^ a ∣ 3 * c := w872204.dvd_of_dvd_mul_right w084204
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (w432456 _).2.1 (by rw [w522437]; push_cast; exact dvd_trans w999239 ⟨2, by ring⟩)
        have w722820 : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (w432456 _).2.1 (by rw [w522437]; push_cast; exact dvd_trans w999239 ⟨3, by ring⟩)
        have w766565 := w490472 w w966046 kX hX1
        have w234395 := w490472 w w597482 kY w722820
        refine (hInj L (W.baseChange L) w p _ _ _ _ w862942 h w431484 hp w258551 w509449 w048664 hR ?_ ?_).1
        · have w694113 : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := w646796 w766565 6 (by norm_num)
          rw [← map_pow, ← map_pow, w810115] at hlt
          rw [w694113]
          exact hlt
        · have w694113 : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := w646796 w234395 4 (by norm_num)
          rw [← map_pow, ← map_pow, w660755] at hlt
          rw [w694113]
          exact hlt

end w387988
