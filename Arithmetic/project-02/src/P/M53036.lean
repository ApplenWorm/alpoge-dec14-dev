import P.M84505
import P.M90892

noncomputable section
namespace w439130.v240138.w692647
open w563048.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open w285463.w201363

namespace w156118
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : v921748 K L} {u : L}

theorem v671448 {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.v456744 z0).2 h
    rw [x.w719894 z0, exp_le_exp]
    omega

theorem v915263 (h : x.v121985 u = 1) : u ≠ 0 := fun e => by simp [e, v921748.v121985] at h

theorem v722519 (h : x.v121985 u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.w719894 (zpow_ne_zero n (v915263 h)), x.w674486, h, mul_one]

theorem v834441 (h : x.v121985 u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.v121985 z) = 1 := by
  rw [map_div₀, v722519 h, x.w719894 z0, div_self exp_ne_zero]

theorem v504179 {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem w571189 (h : x.v121985 u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : w011663 x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [v921748.v121985]
  have p0 := zpow_ne_zero (x.v121985 z) (v915263 h)
  have w579066 : J (z / u ^ x.v121985 z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (v834441 h z0).le
  have h2 := r (z / u ^ x.v121985 z)⁻¹ (by rw [map_inv₀, v834441 h z0, inv_one])
  have h3 := w852190 _ w579066
  have h4 := HahnSeries.order_mul w579066 ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, v504179 e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem w655810 [IsAlgClosed K] [w523590 K L] (h : x.v121985 u = 1) : ∃ J, w011663 x u J := by
  have u0 := v915263 h
  have hu : x.1 u = exp (-1) := by rw [x.w719894 u0, h]
  have hu1 : x.1 u < 1 := (x.v456744 u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (w425345 x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have w845218 : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (w886453 e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (v671448 (x.w350113 ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let w119405 := J ι ϖ hd hϖ w845218
  have w257249 : w119405 ϖ = PowerSeries.X := w247969 ι ϖ hd hϖ w845218
  have w380577 : ∀ c, w119405 (ι c) = PowerSeries.C c := w675048 ι ϖ hd hϖ w845218
  have hinj : Function.Injective w119405 := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra w713276
    have z0 : (z : L) ≠ 0 := fun e => w713276 (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.w866371 z).2 ((hP _).1 z.2))
    have hw := v834441 h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg w119405 e
    rw [map_mul, hz, zero_mul, map_pow, w257249] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp w119405
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let w917840 : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have w693883 : ∀ z : P, w917840 (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ w917840 with commutes' := fun c => ?_ }, w571189 h ?_ fun z hz => ?_⟩
  · change w917840 ((ι c : P) : L) = _
    rw [w693883, RingHom.comp_apply, w380577, HahnSeries.ofPowerSeries_C, w515638]
  · change w917840 (ϖ : L) = _
    rw [w693883, RingHom.comp_apply, w257249, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (w917840 ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [w693883, RingHom.comp_apply]
    exact w897038 _

variable {J : L →ₐ[K] K⸨X⸩}

theorem v323729 (h : w011663 x u J) : x.v121985 u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem v570682 (h : w011663 x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.w719894 z0, exp_le_exp, neg_le]

theorem shift (h : w011663 x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, v504179 h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [w523590 K L] (h : w011663 x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, v722519 (v323729 h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (v570682 h _ _).1 (v671448 (x.w350113 h1)) 0 (by omega)
  rw [map_sub, J.commutes, w515638, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end w156118

open w156118 in
theorem w426107 (_h : w412992) : w692647.v120403 := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨w655810, fun ⟨_, h⟩ => v323729 h⟩, fun _ h z => ⟨v570682 h z, lead h z, shift h z⟩⟩

end w439130.v240138.w692647
