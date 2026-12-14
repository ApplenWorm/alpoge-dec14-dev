import Mathlib
import P.M81519
import P.M91288

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w406901

open Polynomial

noncomputable section

section w851393

variable {w131897 : Type} [Field w131897]

local notation "alg" => algebraMap w131897[X] (RatFunc w131897)

theorem w203418 (p q : w131897[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective w131897[X] (RatFunc w131897) h

theorem w407747 (p q : w131897[X]) (hq : q ≠ 0) :
    w733392.w053562 (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := w203418 p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold w733392.w053562
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc w131897) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem w095977 (x y : RatFunc w131897) :
    w733392.w053562 (x + y) = w733392.w053562 x + w733392.w053562 y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : w733392.w053562 x = w733392.w053562 (alg x.num / alg x.denom) := by rw [← rep x]
  have w445233 : w733392.w053562 y = w733392.w053562 (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, w445233, w407747 _ _ hx, w407747 _ _ hy, w407747 _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem w868625 : w733392.w053562 (0 : RatFunc w131897) = 0 := by
  simp [w733392.w053562]

def w143168 : RatFunc w131897 →+ RatFunc w131897 where
  toFun := w733392.w053562
  map_zero' := w868625
  map_add' := w095977

theorem w978844 {L : Type} [Field L] (φ : w131897 →+* L) (s : L) (r : RatFunc w131897) (p q : w131897[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact w203418 p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end w851393

section w571054

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

local notation "alg" => algebraMap w131897[X] (RatFunc w131897)
local notation "w820176" => algebraMap w131897 (RatFunc w131897)

variable (l : w131897) (C : AddSubgroup (w733392.w651222 l).toAffine.Point) [Finite C]

theorem w162210 : (w733392.w571884 l C).Finite := (Set.toFinite (C : Set (w733392.w651222 l).toAffine.Point)).sdiff

def v141761 : Finset (w733392.w651222 l).toAffine.Point := (w162210 l C).toFinset

theorem w679867 {T : (w733392.w651222 l).toAffine.Point} : T ∈ v141761 l C ↔ T ∈ w733392.w571884 l C := by
  simp [v141761]

theorem w008117 : w733392.w962158 l C = ∏ T ∈ v141761 l C, (X - Polynomial.C (w733392.w972207 T)) := by
  unfold w733392.w962158 v141761
  exact finprod_mem_eq_finite_toFinset_prod _ (w162210 l C)

theorem w007490 : w733392.w962158 l C ≠ 0 := by
  rw [w008117]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem w859914 {L : Type} [Field L] (φ : w131897 →+* L) (s : L) :
    (w733392.w962158 l C).eval₂ φ s = ∏ T ∈ v141761 l C, (s - φ (w733392.w972207 T)) := by
  rw [w008117, eval₂_finsetProd]
  simp

def term (T : (w733392.w651222 l).toAffine.Point) : RatFunc w131897 :=
  w820176 ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (RatFunc.X - w820176 (w733392.w972207 T)) +
    2 * w820176 ((w733392.f l).eval (w733392.w972207 T)) / (RatFunc.X - w820176 (w733392.w972207 T)) ^ 2

theorem w276980 : w733392.V.w248530 l C = RatFunc.X + ∑ T ∈ v141761 l C, term l T := by
  unfold w733392.V.w248530 v141761
  rw [finsum_mem_eq_finite_toFinset_sum _ (w162210 l C)]
  rfl

theorem w412932 (c : w131897) : RatFunc.X - w820176 c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem w257257 (c : w131897) : RatFunc.X - w820176 c ≠ 0 := by
  rw [w412932]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem w973476 (a b c : w131897) :
    w733392.w053562 (w820176 a / (RatFunc.X - w820176 c) + 2 * w820176 b / (RatFunc.X - w820176 c) ^ 2) =
      -(w820176 a / (RatFunc.X - w820176 c) ^ 2 + 4 * w820176 b / (RatFunc.X - w820176 c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := w257257 (w131897 := w131897) c; simpa using this
  have e : w820176 a / (RatFunc.X - w820176 c) + 2 * w820176 b / (RatFunc.X - w820176 c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, w407747 _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem w473971 : w733392.w053562 (w733392.V.w248530 l C) = 1 - ∑ T ∈ v141761 l C,
    (w820176 ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (RatFunc.X - w820176 (w733392.w972207 T)) ^ 2 +
      4 * w820176 ((w733392.f l).eval (w733392.w972207 T)) / (RatFunc.X - w820176 (w733392.w972207 T)) ^ 3) := by
  have h := map_sum (w143168 (w131897 := w131897)) (term l) (v141761 l C)
  have hX : w733392.w053562 (RatFunc.X : RatFunc w131897) = 1 := by
    rw [← RatFunc.algebraMap_X, w733392.w081220]; simp
  rw [w276980, w095977, hX]
  change 1 + w143168 (∑ T ∈ v141761 l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact w973476 _ _ _

theorem w678999 : ∃ N : w131897[X], w733392.V.w248530 l C * alg (w733392.w962158 l C ^ 2) = alg N := by
  rw [w276980, add_mul]
  have hsum : ∃ p : w131897[X], (∑ T ∈ v141761 l C, term l T) * alg (w733392.w962158 l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : w131897[X], r * alg (w733392.w962158 l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (w733392.w972207 T)) ∣ w733392.w962158 l C := by
        rw [w008117]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (w733392.f l)).eval (w733392.w972207 T)) * (X - Polynomial.C (w733392.w972207 T)) * q ^ 2
        + 2 * Polynomial.C ((w733392.f l).eval (w733392.w972207 T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (w733392.w972207 T) ≠ 0 := by
        have := w257257 (w131897 := w131897) (w733392.w972207 T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * w733392.w962158 l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def w392597 : RatFunc w131897 :=
  alg (w733392.f l) * w733392.w053562 (w733392.V.w248530 l C) ^ 2 - aeval (w733392.V.w248530 l C) (w733392.g l C)

theorem w419116 {L : Type} [Field L] (φ : w131897 →+* L) (z : L) :
    (w733392.g l C).eval₂ φ z = z ^ 3 + φ (w733392.v150566 l) * z ^ 2 + φ (l - 5 * w733392.v379739 l C) * z +
      φ (-4 * w733392.v150566 l * w733392.v379739 l C - 7 * w733392.v405800 l C) := by
  simp [w733392.g]

theorem w520111 (z : RatFunc w131897) :
    aeval z (w733392.g l C) = z ^ 3 + w820176 (w733392.v150566 l) * z ^ 2 + w820176 (l - 5 * w733392.v379739 l C) * z +
      w820176 (-4 * w733392.v150566 l * w733392.v379739 l C - 7 * w733392.v405800 l C) := by
  simp [w733392.g]

def w796981 (N E : w131897[X]) : w131897[X] := derivative N * E - N * derivative E

def w298967 (N E : w131897[X]) : w131897[X] :=
  w733392.f l * w796981 N E ^ 2 -
    (N ^ 3 + Polynomial.C (w733392.v150566 l) * N ^ 2 * E + Polynomial.C (l - 5 * w733392.v379739 l C) * N * E ^ 2 +
      Polynomial.C (-4 * w733392.v150566 l * w733392.v379739 l C - 7 * w733392.v405800 l C) * E ^ 3) * E

theorem v302180 : ∃ N : w131897[X],
    w733392.V.w248530 l C * alg (w733392.w962158 l C ^ 2) = alg N ∧
    w733392.w053562 (w733392.V.w248530 l C) * alg ((w733392.w962158 l C ^ 2) ^ 2) = alg (w796981 N (w733392.w962158 l C ^ 2)) ∧
    w392597 l C * alg ((w733392.w962158 l C ^ 2) ^ 4) = alg (w298967 l C N (w733392.w962158 l C ^ 2)) := by
  obtain ⟨N, hN⟩ := w678999 l C
  have w076856 : w733392.w962158 l C ^ 2 ≠ 0 := pow_ne_zero _ (w007490 l C)
  generalize w733392.w962158 l C ^ 2 = E at hN w076856 ⊢
  have w796217 : alg E ≠ 0 := RatFunc.algebraMap_ne_zero w076856
  have hX : w733392.V.w248530 l C = alg N / alg E := by rw [eq_div_iff w796217]; exact hN
  have w660390 : w733392.w053562 (w733392.V.w248530 l C) = alg (w796981 N E) / (alg E) ^ 2 := by
    rw [hX, w407747 _ _ w076856]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [w660390, (algebraMap w131897[X] (RatFunc w131897)).map_pow]; field_simp
  · rw [w392597, w520111, w660390, hX, w298967]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem w175296 {L : Type} [Field L] (φ : w131897 →+* L) (s : L) (hs : (w733392.w962158 l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (w392597 l C) = (w733392.f l).eval₂ φ s * (RatFunc.eval φ s (w733392.w053562 (w733392.V.w248530 l C))) ^ 2 -
      (w733392.g l C).eval₂ φ (RatFunc.eval φ s (w733392.V.w248530 l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := v302180 l C
  have hE : (w733392.w962158 l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have w238992 : ((w733392.w962158 l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have w370334 : ((w733392.w962158 l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [w978844 φ s _ _ _ hN hE, w978844 φ s _ _ _ hN2 w238992, w978844 φ s _ _ _ hA w370334, w419116]
  generalize w733392.w962158 l C ^ 2 = E at hE w238992 w370334 ⊢
  simp only [w298967, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at w238992 w370334 ⊢
  field_simp

end w571054


section Val

variable {w131897 : Type} [Field w131897] {L : Type} [Field L] [Algebra w131897 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap w131897 L

theorem w185297 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) (c : w131897) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem w375114 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) (p : w131897[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (w185297 w hw _) (pow_le_one' ha i)

theorem w301269 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) (p : w131897[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (w185297 w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem w049694 {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem w127987 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : w131897[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := w301269 w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (w049694 w hε hε0).le

theorem w491206 {M : Type} [Field M] (ι : RatFunc w131897 →+* M) :
    ∃ V : ValuationSubring M, (∀ c : w131897, c ≠ 0 → V.valuation (ι (algebraMap w131897 (RatFunc w131897) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX w131897).valuation (RatFunc w131897) with w961853
  set w669257 := v0.valuationSubring
  have hmem : ∀ p : w131897[X], algebraMap w131897[X] (RatFunc w131897) p ∈ w669257 := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX w131897).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let w971688 : w669257 →+* M := ι.comp w669257.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing w971688
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : w131897, V.valuation (ι (algebraMap w131897 (RatFunc w131897) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [w971688, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap w131897 (RatFunc w131897) c)) *
        V.valuation (ι (algebraMap w131897 (RatFunc w131897) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra w713276
    have : V.valuation (ι (algebraMap w131897 (RatFunc w131897) c)) < 1 := lt_of_le_of_ne (h1 c) w713276
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap w131897[X] (RatFunc w131897) Polynomial.X ∈ w669257 := hmem _
    set x0 : w669257 := ⟨_, hXm⟩
    have w247376 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc w131897) * (b : RatFunc w131897) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have w483761 : ¬ IsUnit (w971688.codRestrict V.toSubring hV x0) := fun h => w247376 (hloc.map_nonunit _ h)
    have w911673 := (V.valuation_lt_one_iff (w971688.codRestrict V.toSubring hV x0)).mp w483761
    simpa [w971688, x0, RatFunc.algebraMap_X] using w911673

end Val

section w088293

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] {L : Type} [Field L] [Algebra w131897 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap w131897 L

theorem w423251 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) (c : w131897) : am c ∈ w.integer :=
  w185297 w hw c

theorem w421603 {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem w197113 {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem w797134 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) (l : w131897) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η w555256 : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (w469865 : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : w555256 = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (w733392.v150566 l) - ε⁻¹ - c) : w (w555256 - c) < 1 := by
  have hu1 := w197113 w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have w082701 : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, w421603 hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := w185297 w hw l
  have w158765 : am (w733392.v150566 l) = -(1 + am l) := by simp [w733392.v150566]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : w555256 - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, w158765]
    linear_combination t ^ 2 * hη + t ^ 2 * w469865 +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * w082701
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * w082701
  have w342257 : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have w000344 : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' w342257.le htv
  have w404545 : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' w000344.le htv
  have w430726 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) w342257
      · rw [map_mul]; exact mul_lt_one' hA' w000344
      · rw [map_mul]; exact mul_lt_one' hB' w404545
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have w682118 : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B w342257
  · rw [map_mul]; exact mul_lt_one' w682118 w430726

end w088293

theorem w971223 {L : Type} [Field L] (e T1 w074002 r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * w074002 * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + w074002 * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + w074002 * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + w074002 * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * w074002)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * w074002 + r2 * e) + 2 * (1 + lL) * (w074002 + r1 * e) -
        2 * lL * (T1 + 2 * w074002 * e + r2 * e ^ 2) +
        (T1 + 2 * w074002 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + w074002 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + w074002 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + w074002 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + w074002 * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem w112153 {L : Type} [Field L] (S : Subring L) {e T1 w074002 r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : w074002 ∈ S) (hr1 : r1 ∈ S) (w367731 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * w074002 + r2 * e) + 2 * (1 + lL) * (w074002 + r1 * e) -
        2 * lL * (T1 + 2 * w074002 * e + r2 * e ^ 2) +
        (T1 + 2 * w074002 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + w074002 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + w074002 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + w074002 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + w074002 * e + r1 * e ^ 2)) ∈ S := by
  have w570428 : (2 : L) ∈ S := ofNat_mem S 2
  have w074350 : (3 : L) ∈ S := ofNat_mem S 3
  have w888237 : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + w074002 * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * w074002 * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem w570428 h2) he)) (S.mul_mem w367731 (S.pow_mem he 2))
  have w239942 : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + w074002 * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * w074002 * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at w239942 ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section w674385

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] {L : Type} [Field L] [Algebra w131897 L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap w131897 L

variable (l : w131897) (C : AddSubgroup (w733392.w651222 l).toAffine.Point) [Finite C]

theorem w523649 : ∑ T ∈ v141761 l C, am ((derivative (w733392.f l)).eval (w733392.w972207 T)) = am (w733392.v379739 l C) := by
  rw [w733392.v379739, finsum_mem_eq_finite_toFinset_sum _ (w162210 l C), map_sum]; rfl

theorem w716967 : ∑ T ∈ v141761 l C, (am (w733392.w972207 T) * am ((derivative (w733392.f l)).eval (w733392.w972207 T)) +
    2 * am ((w733392.f l).eval (w733392.w972207 T))) = am (w733392.v405800 l C) := by
  rw [w733392.v405800, finsum_mem_eq_finite_toFinset_sum _ (w162210 l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem w491147 (hw : ∀ c : w131897, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {w938317 w297054 : L}
    (hX : w938317 = ε⁻¹ + ∑ T ∈ v141761 l C, (am ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (ε⁻¹ - am (w733392.w972207 T)) +
      2 * am ((w733392.f l).eval (w733392.w972207 T)) / (ε⁻¹ - am (w733392.w972207 T)) ^ 2))
    (w660390 : w297054 = 1 - ∑ T ∈ v141761 l C, (am ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (ε⁻¹ - am (w733392.w972207 T)) ^ 2 +
      4 * am ((w733392.f l).eval (w733392.w972207 T)) / (ε⁻¹ - am (w733392.w972207 T)) ^ 3)) :
    w ((w733392.f l).eval₂ am ε⁻¹ * w297054 ^ 2 - (w733392.g l C).eval₂ am w938317) < 1 := by
  set A : (w733392.w651222 l).toAffine.Point → L := fun T => am ((derivative (w733392.f l)).eval (w733392.w972207 T)) with hA
  set B : (w733392.w651222 l).toAffine.Point → L := fun T => am ((w733392.f l).eval (w733392.w972207 T)) with hB
  set c : (w733392.w651222 l).toAffine.Point → L := fun T => am (w733392.w972207 T) with hc
  set u : (w733392.w651222 l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have w906234 : ∀ T, c T ∈ w.integer := fun T => w423251 w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => w423251 w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => w423251 w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => w197113 w hε (w906234 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have w391890 : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have w560246 : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => w421603 hε0 (hu0 T)
  set r : (w733392.w651222 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (w733392.w651222 l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have w023841 : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * w391890 T
  have w766462 : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * w391890 T
  set w288486 := ∑ T ∈ v141761 l C, r T
  set w468430 := ∑ T ∈ v141761 l C, q T
  have w653026 : w288486 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, w906234, w560246]
  have w337119 : w468430 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, w906234, w560246]
  have e1 : ∑ T ∈ v141761 l C, A T = am (w733392.v379739 l C) := w523649 l C
  have e2 : ∑ T ∈ v141761 l C, (c T * A T + 2 * B T) = am (w733392.v405800 l C) := w716967 l C
  have w093696 : w938317 = ε⁻¹ * (1 + am (w733392.v379739 l C) * ε ^ 2 + am (w733392.v405800 l C) * ε ^ 3 + ε ^ 4 * w288486) := by
    have h1 : ε * w938317 = 1 + am (w733392.v379739 l C) * ε ^ 2 + am (w733392.v405800 l C) * ε ^ 3 + ε ^ 4 * w288486 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => w023841 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have w195924 : w297054 = 1 - (am (w733392.v379739 l C) * ε ^ 2 + 2 * am (w733392.v405800 l C) * ε ^ 3 + ε ^ 4 * w468430) := by
    rw [w660390, Finset.sum_congr rfl fun T _ => w766462 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (w733392.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [w733392.f]
  have h2 : am (w733392.v150566 l) = -(1 + am l) := by simp [w733392.v150566]
  have h3 : am (l - 5 * w733392.v379739 l C) = am l - 5 * am (w733392.v379739 l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * w733392.v150566 l * w733392.v379739 l C - 7 * w733392.v405800 l C) =
      -4 * -(1 + am l) * am (w733392.v379739 l C) - 7 * am (w733392.v405800 l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, w733392.v150566]
  rw [w419116, hf, h2, h3, h4, w093696, w195924, w971223 _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have w857782 : am (w733392.v379739 l C) ∈ w.integer := w423251 w hw _
  have w944431 : am (w733392.v405800 l C) ∈ w.integer := w423251 w hw _
  have w717807 : am l ∈ w.integer := w423251 w hw _
  have w360091 : ε ∈ w.integer := hε.le
  generalize am (w733392.v379739 l C) = T1 at w857782 ⊢
  generalize am (w733392.v405800 l C) = w074002 at w944431 ⊢
  generalize am l = lL at w717807 ⊢
  generalize w288486 = r1 at w653026 ⊢
  generalize w468430 = r2 at w337119 ⊢
  generalize ε = e at w360091 ⊢
  exact w112153 w.integer w360091 w857782 w944431 w653026 w337119 w717807

end w674385


section Main

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

open WeierstrassCurve WeierstrassCurve.Affine

theorem w945618 (l : w131897) (L : Type) [Field L] [Algebra w131897 L] [DecidableEq L] {x y : w131897}
    (h : (w733392.w651222 l).toAffine.Nonsingular x y) :
    ∃ h', w733392.V.w910061 l L (Point.some x y h) = Point.some (algebraMap w131897 L x) (algebraMap w131897 L y) h' :=
  ⟨_, rfl⟩

theorem w965694 (l : w131897) {L : Type} [Field L] [Algebra w131897 L] (x y : L) :
    ((w733392.w651222 l).toAffine⁄L).Equation x y ↔ y ^ 2 = (w733392.f l).eval₂ (algebraMap w131897 L) x := by
  rw [equation_iff]
  simp only [w733392.w651222, w733392.v150566, w733392.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem w680441 (w071422 : w733392.V.w130534) (l : w131897) (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    (C : AddSubgroup (w733392.w651222 l).toAffine.Point) [Finite C] : w392597 l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc w131897)
  obtain ⟨V, hVc, w693917⟩ := w491206 (algebraMap (RatFunc w131897) L)
  set w := V.valuation
  have hw : ∀ c : w131897, c ≠ 0 → w (algebraMap w131897 L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply w131897 (RatFunc w131897) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc w131897) L RatFunc.X with w262948
  have hε : w ε < 1 := w693917
  have hε0 : ε ≠ 0 := by
    rw [w262948]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have w607756 : 1 < w ε⁻¹ := w049694 w hε hε0
  have w554500 : ∀ c : w131897, ε⁻¹ ≠ algebraMap w131897 L c := fun c h => by
    have := w185297 w hw c; rw [← h] at this; exact absurd w607756 (not_lt.mpr this)
  have hinj : ∀ p : w131897[X], p ≠ 0 → p.eval₂ (algebraMap w131897 L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := w127987 w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors w131897[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : w131897[X] →ₐ[w131897] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : w131897[X] →ₐ[w131897] L) hφ
  have w000881 : ∀ r, RatFunc.eval (algebraMap w131897 L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have w249483 : φ RatFunc.X = ε⁻¹ := by rw [← w000881, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap w131897 (RatFunc w131897) c) = algebraMap w131897 L c := fun c => φ.commutes c
  have w944510 : RatFunc.eval (algebraMap w131897 L) ε⁻¹ (w733392.V.w248530 l C) = ε⁻¹ + ∑ T ∈ v141761 l C,
      (algebraMap w131897 L ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (ε⁻¹ - algebraMap w131897 L (w733392.w972207 T)) +
        2 * algebraMap w131897 L ((w733392.f l).eval (w733392.w972207 T)) / (ε⁻¹ - algebraMap w131897 L (w733392.w972207 T)) ^ 2) := by
    rw [w000881, w276980, map_add, map_sum, w249483]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, w249483, hφc]
  have w666338 : RatFunc.eval (algebraMap w131897 L) ε⁻¹ (w733392.w053562 (w733392.V.w248530 l C)) = 1 - ∑ T ∈ v141761 l C,
      (algebraMap w131897 L ((derivative (w733392.f l)).eval (w733392.w972207 T)) / (ε⁻¹ - algebraMap w131897 L (w733392.w972207 T)) ^ 2 +
        4 * algebraMap w131897 L ((w733392.f l).eval (w733392.w972207 T)) / (ε⁻¹ - algebraMap w131897 L (w733392.w972207 T)) ^ 3) := by
    rw [w000881, w473971, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, w249483, hφc]
  have w258240 : (w733392.w962158 l C).eval₂ (algebraMap w131897 L) ε⁻¹ ≠ 0 := hinj _ (w007490 l C)
  have hR : w (RatFunc.eval (algebraMap w131897 L) ε⁻¹ (w392597 l C)) < 1 := by
    rw [w175296 l C _ _ w258240]; exact w491147 w l C hw hε hε0 w944510 w666338
  have w640264 : (2 : L) ≠ 0 := by
    have := (algebraMap w131897 L).injective.ne (two_ne_zero (α := w131897)); simpa using this
  have w484438 : (w733392.f l).eval₂ (algebraMap w131897 L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap w131897 L l) := by simp [w733392.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((w733392.f l).eval₂ (algebraMap w131897 L) ε⁻¹) two_pos
  rw [w484438] at hη
  have w458178 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact w554500 0 (by rw [map_zero]; exact h)
      · exact w554500 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact w554500 l (sub_eq_zero.mp h)
  have hS : ((w733392.w651222 l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [w965694, hη, w484438]
    · simp [w733392.w651222]
      intro h; apply w458178
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left w640264
  let S : ((w733392.w651222 l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ w733392.V.w910061 l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : w733392.V.w910061 l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((w733392.w651222 l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := w945618 l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact w554500 x h.1
  have w370334 : (w733392.w962158 l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (w007490 l C))
  have w166196 : (w392597 l C).denom ∣ (w733392.w962158 l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := v302180 l C
    refine (RatFunc.denom_dvd w370334).mpr ⟨w298967 l C N (w733392.w962158 l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero w370334)]; exact hA
  have hroots : ∀ T ∈ v141761 l C, (w392597 l C).num.eval (w733392.w972207 T) = 0 := by
    intro T hT
    obtain ⟨w807069, w404670⟩ := (w679867 l C).mp hT
    cases T with
    | zero => exact (w404670 rfl).elim
    | some x y w536135 =>
      show (w392597 l C).num.eval x = 0
      obtain ⟨hT'', w883945⟩ := w945618 l L w536135
      have w713276 : ε⁻¹ ≠ algebraMap w131897 L x := w554500 x
      have w081924 : S + w733392.V.w910061 l L (.some x y w536135) =
          .some _ _ (nonsingular_add hS hT'' (fun h => w713276 h.1)) := by
        rw [w883945]; exact Point.add_of_X_ne w713276
      have w218647 := (w965694 l _ _).mp (nonsingular_add hS hT'' (fun h => w713276 h.1)).1
      have w255176 : ((w733392.w651222 l).toAffine⁄L).addX ε⁻¹ (algebraMap w131897 L x)
          (((w733392.w651222 l).toAffine⁄L).slope ε⁻¹ (algebraMap w131897 L x) η (algebraMap w131897 L y)) =
          ((η - algebraMap w131897 L y) / (ε⁻¹ - algebraMap w131897 L x)) ^ 2 -
          algebraMap w131897 L (w733392.v150566 l) - ε⁻¹ - algebraMap w131897 L x := by
        rw [slope_of_X_ne w713276]
        simp [w733392.w651222, WeierstrassCurve.baseChange]
      have w469865 : algebraMap w131897 L y ^ 2 = algebraMap w131897 L x * (algebraMap w131897 L x - 1) *
          (algebraMap w131897 L x - algebraMap w131897 L l) := by
        rw [(w965694 l _ _).mp hT''.1]; simp [w733392.f]
      have hxP : w733392.w972207 (S + w733392.V.w910061 l L (.some x y w536135)) = ((w733392.w651222 l).toAffine⁄L).addX ε⁻¹
          (algebraMap w131897 L x)
          (((w733392.w651222 l).toAffine⁄L).slope ε⁻¹ (algebraMap w131897 L x) η (algebraMap w131897 L y)) := by
        rw [w081924]; rfl
      have w883883 : w733392.V.w281531 (S + w733392.V.w910061 l L (.some x y w536135)) = ((w733392.w651222 l).toAffine⁄L).addY ε⁻¹
          (algebraMap w131897 L x) η
          (((w733392.w651222 l).toAffine⁄L).slope ε⁻¹ (algebraMap w131897 L x) η (algebraMap w131897 L y)) := by
        rw [w081924]; rfl
      set w555256 := ((w733392.w651222 l).toAffine⁄L).addX ε⁻¹ (algebraMap w131897 L x)
          (((w733392.w651222 l).toAffine⁄L).slope ε⁻¹ (algebraMap w131897 L x) η (algebraMap w131897 L y)) with w775730
      set yp := ((w733392.w651222 l).toAffine⁄L).addY ε⁻¹ (algebraMap w131897 L x) η
          (((w733392.w651222 l).toAffine⁄L).slope ε⁻¹ (algebraMap w131897 L x) η (algebraMap w131897 L y)) with w948994
      have w788995 := w218647
      have hxp := w255176
      have w740289 := w797134 w hw l hε hε0 (w185297 w hw x) (w185297 w hw y) hη w469865 hxp
      have w915524 : w w555256 ≤ 1 := by
        have : w555256 = algebraMap w131897 L x + (w555256 - algebraMap w131897 L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (w185297 w hw x) w740289.le)
      have w705383 : (w733392.w962158 l C).eval₂ (algebraMap w131897 L) w555256 ≠ 0 := by
        rw [w859914, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨w317522, w388132⟩ := (w679867 l C).mp hT'
        cases T' with
        | zero => exact w388132 rfl
        | some x' y' h' =>
          obtain ⟨h'', w171468⟩ := w945618 l L h'
          have hx' : w555256 = algebraMap w131897 L x' := sub_eq_zero.mp h0
          have w574403 := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => w713276 h.1)) (h₂ := h'')).mp hx'
          rw [← w081924, ← w171468] at w574403
          rcases w574403 with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y w536135) (C.sub_mem w317522 w807069)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y w536135) (C.sub_mem (C.neg_mem w317522) w807069)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, w291978⟩ := w071422 w131897 l w308160 w239942 C L S hSC _ w807069
      have hxS : w733392.w972207 S = ε⁻¹ := rfl
      have hyS : w733392.V.w281531 S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, w883883, hxS, hyS] at w291978
      have hf2 : (w733392.f l).eval₂ (algebraMap w131897 L) w555256 *
          (RatFunc.eval (algebraMap w131897 L) w555256 (w733392.w053562 (w733392.V.w248530 l C))) ^ 2 =
          (w733392.f l).eval₂ (algebraMap w131897 L) ε⁻¹ *
          (RatFunc.eval (algebraMap w131897 L) ε⁻¹ (w733392.w053562 (w733392.V.w248530 l C))) ^ 2 := by
        rw [← w788995, w484438, ← hη, ← mul_pow, ← mul_pow, w291978]
      have w459369 : RatFunc.eval (algebraMap w131897 L) w555256 (w392597 l C) =
          RatFunc.eval (algebraMap w131897 L) ε⁻¹ (w392597 l C) := by
        rw [w175296 l C _ _ w705383, w175296 l C _ _ w258240, hv1, hf2]
      have w796492 : (w392597 l C).denom.eval₂ (algebraMap w131897 L) w555256 ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ w166196 h
        rw [eval₂_pow, eval₂_pow] at this
        exact w705383 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have w262920 : (w392597 l C).num.eval₂ (algebraMap w131897 L) w555256 =
          RatFunc.eval (algebraMap w131897 L) w555256 (w392597 l C) * (w392597 l C).denom.eval₂ (algebraMap w131897 L) w555256 := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ w796492]
      have w056385 : w ((w392597 l C).num.eval₂ (algebraMap w131897 L) w555256) < 1 := by
        rw [w262920, map_mul, w459369, mul_comm]
        exact mul_lt_one' (w375114 w hw _ w915524) hR
      have hdiff := w301269 w hw (w392597 l C).num w915524 (w185297 w hw x) w740289
      have hwc : w ((w392597 l C).num.eval₂ (algebraMap w131897 L) (algebraMap w131897 L x)) < 1 := by
        have e : (w392597 l C).num.eval₂ (algebraMap w131897 L) (algebraMap w131897 L x) =
            (w392597 l C).num.eval₂ (algebraMap w131897 L) w555256 -
              ((w392597 l C).num.eval₂ (algebraMap w131897 L) w555256 -
                (w392597 l C).num.eval₂ (algebraMap w131897 L) (algebraMap w131897 L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt w056385 hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra w183632
      rw [hw _ w183632] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (w392597 l C).denom = 1 := by
    by_contra w713276
    have w295639 := RatFunc.monic_denom (w392597 l C)
    have w247376 : ¬ IsUnit (w392597 l C).denom := fun hu => w713276 (w295639.isUnit_iff.mp hu)
    obtain ⟨q, w751579, w146431⟩ := WfDvdMonoid.exists_irreducible_factor w247376 (RatFunc.denom_ne_zero _)
    have w330795 : q ∣ ∏ T ∈ v141761 l C, (X - Polynomial.C (w733392.w972207 T)) := by
      have h1 := w146431.trans w166196
      rw [← pow_mul] at h1
      have h2 := w751579.prime.dvd_of_dvd_pow h1
      rwa [w008117] at h2
    obtain ⟨T, hT, w679150⟩ := (w751579.prime.dvd_finsetProd_iff _).mp w330795
    have w812489 := w751579.associated_of_dvd (irreducible_X_sub_C _) w679150
    have w098450 : (X - Polynomial.C (w733392.w972207 T)) ∣ (w392597 l C).denom := w812489.symm.dvd.trans w146431
    rw [dvd_iff_isRoot] at w098450
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (w392597 l C)
    have h3 := congrArg (Polynomial.eval (w733392.w972207 T)) huv
    have w937794 : ((w392597 l C).denom).eval (w733392.w972207 T) = 0 := w098450
    rw [eval_add, eval_mul, eval_mul, hroots T hT, w937794, eval_one] at h3
    simp at h3
  have w907243 : w392597 l C = algebraMap w131897[X] (RatFunc w131897) (w392597 l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (w392597 l C)]
    rw [hB0, map_one, div_one]
  rw [w907243] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra w713276
  have := w127987 w hw hε hε0 (w392597 l C).num (fun h => w713276 (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end w733392.V.w406901

namespace w733392.V

open Polynomial w733392.V.w406901

theorem w714755 : w733392.V.w628310 := by
  intro w131897 _ _ _ l w308160 w239942 C _
  exact sub_eq_zero.mp (w680441 w733392.V.w047523 l w308160 w239942 C)

theorem w011929 : w733392.V.w157720 := by
  intro w131897 _ _ _ l w308160 w239942 C _
  have hcard : 0 < w733392.v121985 l C := Nat.card_pos
  have hn : (w733392.v121985 l C : w131897) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (w733392.v121985 l C : RatFunc w131897) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have w536068 := w714755 w131897 l w308160 w239942 C
  obtain ⟨N, hN⟩ := w678999 l C
  have w076856 : w733392.w962158 l C ^ 2 ≠ 0 := pow_ne_zero _ (w007490 l C)
  generalize w733392.w962158 l C ^ 2 = E at hN w076856
  have w796217 : algebraMap w131897[X] (RatFunc w131897) E ≠ 0 := RatFunc.algebraMap_ne_zero w076856
  have hX : w733392.V.w248530 l C = algebraMap w131897[X] (RatFunc w131897) N / algebraMap w131897[X] (RatFunc w131897) E := by
    rw [eq_div_iff w796217]; exact hN
  have hCE : Polynomial.C (w733392.v121985 l C : w131897) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) w076856
  have w393951 : w733392.V.w136728 l C = algebraMap w131897[X] (RatFunc w131897) (N + Polynomial.C (w733392.v150566 l / 3) * E) /
      algebraMap w131897[X] (RatFunc w131897) (Polynomial.C (w733392.v121985 l C : w131897) * E) := by
    rw [w733392.V.w136728, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : w733392.w053562 (w733392.V.w136728 l C) = w733392.w053562 (w733392.V.w248530 l C) / (w733392.v121985 l C : RatFunc w131897) := by
    rw [w393951, w407747 _ _ hCE, hX, w407747 _ _ w076856]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (w733392.V.w136728 l C) (w733392.w552813 l C) = aeval (w733392.V.w248530 l C) (w733392.g l C) /
      (w733392.v121985 l C : RatFunc w131897) ^ 3 := by
    have w745081 : (algebraMap w131897 (RatFunc w131897) (w733392.v121985 l C : w131897)) * w733392.V.w136728 l C -
        algebraMap w131897 (RatFunc w131897) (w733392.v150566 l / 3) = w733392.V.w248530 l C := by
      rw [w733392.V.w136728, map_natCast]; field_simp; ring
    rw [w733392.w552813, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [w745081]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← w536068]
  field_simp

end w733392.V
