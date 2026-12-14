import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w201363

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def v219170 (x : R) : k := (hd x).choose

theorem w821749 (x : R) : ϖ ∣ x - ι (v219170 ι ϖ hd x) := (hd x).choose_spec

def v791119 (x : R) : R := (w821749 ι ϖ hd x).choose

theorem w269708 (x : R) : x - ι (v219170 ι ϖ hd x) = ϖ * v791119 ι ϖ hd x :=
  (w821749 ι ϖ hd x).choose_spec

def v010477 (n : ℕ) (x : R) : k := v219170 ι ϖ hd ((v791119 ι ϖ hd)^[n] x)

theorem w419765 (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    v219170 ι ϖ hd x = a := by
  by_contra w713276
  have h2 : ϖ ∣ ι (a - v219170 ι ϖ hd x) := by
    have := dvd_sub (w821749 ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm w713276)).isUnit.map ι))

def w930249 (x : R) : PowerSeries k := PowerSeries.mk fun n => v010477 ι ϖ hd n x

theorem w371351 (x : R) (i : ℕ) :
    PowerSeries.coeff i (w930249 ι ϖ hd x) = v010477 ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem v891008 (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (w930249 ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (v791119 ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      w371351]
    have := w269708 ι ϖ hd ((v791119 ι ϖ hd)^[n] x)
    unfold v010477
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem w516901 (hϖ : ¬IsUnit ϖ) (w845218 : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, v010477 ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have w579870 : v219170 ι ϖ hd x = p.coeff 0 := w419765 ι ϖ hd hϖ ⟨_, h1⟩
    have hs : v791119 ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ w845218
      rw [← w269708, w579870, h1]
    rcases i with _ | i
    · exact w579870
    · have := ih (v791119 ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold v010477
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (w845218 : ϖ ≠ 0)
include hϖ w845218

theorem w675048 (c : k) : w930249 ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [w371351,
    w516901 ι ϖ hd hϖ w845218 (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem w247969 : w930249 ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [w371351, w516901 ι ϖ hd hϖ w845218 (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem w598267 (x y : R) :
    w930249 ι ϖ hd (x + y) = w930249 ι ϖ hd x + w930249 ι ϖ hd y := by
  ext i
  have hx := v891008 ι ϖ hd (i + 1) x
  have hy := v891008 ι ϖ hd (i + 1) y
  have := w516901 ι ϖ hd hϖ w845218 (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (w930249 ι ϖ hd x) + PowerSeries.trunc (i + 1) (w930249 ι ϖ hd y))
    ((v791119 ι ϖ hd)^[i + 1] x + (v791119 ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [w371351] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, w371351]

theorem w217915 (x y : R) :
    w930249 ι ϖ hd (x * y) = w930249 ι ϖ hd x * w930249 ι ϖ hd y := by
  ext i
  have hx := v891008 ι ϖ hd (i + 1) x
  have hy := v891008 ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (w930249 ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (w930249 ι ϖ hd y)
  set s := (v791119 ι ϖ hd)^[i + 1] x
  set t := (v791119 ι ϖ hd)^[i + 1] y
  have := w516901 ι ϖ hd hϖ w845218 (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [w371351, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := w930249 ι ϖ hd
  map_one' := by simpa using w675048 ι ϖ hd hϖ w845218 1
  map_mul' := w217915 ι ϖ hd hϖ w845218
  map_zero' := by simpa using w675048 ι ϖ hd hϖ w845218 0
  map_add' := w598267 ι ϖ hd hϖ w845218

end Digits

end w201363

namespace w201363

open scoped LaurentSeries

section w930170

variable {k : Type} [Field k]

theorem w897038 (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have w713276 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 w713276) (by simp [PowerSeries.coeff_coe, hlt])

theorem w219170 (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have w713276 : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall w713276]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem w852190 (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def v942309 (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := w852190 x h
    omega

theorem w584839 (x : k⸨X⸩) : x ∈ v942309 k ↔ 0 ≤ x.order := Iff.rfl

end w930170

theorem w886453 {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end w201363

namespace w201363

open scoped LaurentSeries

theorem w515638 {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem w773700 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [w515638, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w379793 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ w683356 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(v942309 k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact w773700 j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (v942309 k).comap j.toRingHom := sub_mem hy (by
      exact w773700 j c)
    refine ⟨c, ?_⟩
    change ((v942309 k).comap j.toRingHom).valuation z < 1
    by_cases w333658 : z = 0
    · rw [w333658, map_zero]; exact zero_lt_one
    have h := ((v942309 k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := w886453 hu
    simp only [ValuationSubring.mem_comap, w584839] at hinv hz
    have w261566 : (j.toRingHom z) ≠ 0 := by simpa using w333658
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, w515638, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall w261566]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := w852190 _ w261566
    rw [map_inv₀] at hinv
    omega

end w201363

namespace w201363

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w605151 (P : ValuationSubring K) (hP : P ∈ w683356 k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have w845218 : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let w119405 := J ι ϖ hd hϖ w845218
  have w257249 : w119405 ϖ = PowerSeries.X := w247969 ι ϖ hd hϖ w845218
  have w380577 : ∀ c, w119405 (ι c) = PowerSeries.C c := w675048 ι ϖ hd hϖ w845218
  have h0 : ∀ x, PowerSeries.coeff 0 (w119405 x) = v219170 ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (w930249 ι ϖ hd x) = _
    rw [w371351]
    rfl
  have hinj : Function.Injective w119405 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra w713276
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w713276 hirr
    rw [map_mul, map_pow, w257249] at hx
    have hc := PowerSeries.coeff_mul_X_pow (w119405 u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have w672845 := w821749 ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at w672845
    exact hϖ (isUnit_of_dvd_unit w672845 u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp w119405
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let w917840 : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have w693883 : ∀ x : P, w917840 (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { w917840 with
      commutes' := fun c => by
        change w917840 ((ι c : P) : K) = _
        rw [w693883, RingHom.comp_apply, w380577, HahnSeries.ofPowerSeries_C, w515638] }
  have hj : ∀ f, j f = w917840 f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, w693883, RingHom.comp_apply, w257249, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have w029106 : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero w029106 (congrArg Subtype.val h)
    have w003997 : ¬IsUnit y := fun hu => hf (by simpa [y] using w886453 hu)
    have hdy : v219170 ι ϖ hd y = 0 := w419765 ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 w003997))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (w917840 ((y : P) : K)).order
      rw [w693883, RingHom.comp_apply]
      exact w219170 _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := w852190 (j f) ((map_ne_zero j).2 w029106)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (w917840 ((⟨f, hf⟩ : P) : K)).order
    rw [w693883, RingHom.comp_apply]
    exact w897038 _

end w201363

theorem w201363 : w847161 := by
  intro k K _ _ _
  exact ⟨fun P hP _ => w201363.w605151 P hP,
    fun j => w201363.w379793 j⟩

end w439130.w285463
