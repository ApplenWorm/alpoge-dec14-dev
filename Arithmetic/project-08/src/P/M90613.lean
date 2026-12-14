module
public import P.M47329
public import P.M64465
public import P.M83008

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem w530831 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (w362772 j₀ t).map f = w362772 j₀ (f t) := by
  unfold w362772
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem w045689 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((w362772 j₀ t).preΨ n).map f = (w362772 j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, w530831]

private def w884371 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def w632820 (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem w898493 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (w884371 j₀ t) = w884371 j₀ (f t) := by
  unfold w884371
  split_ifs <;> simp

private theorem w673405 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (w362772 j₀ t).Δ = 1259712 * w884371 j₀ t := by
  unfold w362772 w884371
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem w314311 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (w362772 j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold w362772
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem w923209 {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : w884371 j₀ t ≠ 0) (hΔ : (w362772 j₀ t).Δ ≠ 0) :
    w420111 (w362772 j₀ t) - j₀ = 1728 * t ^ w632820 j₀ / w884371 j₀ t := by
  rw [w420111, div_sub' hΔ, div_eq_div_iff hΔ hd, w673405, w314311]
  rcases hj with rfl | rfl <;> simp [w632820, w884371] <;> ring

private def w088001 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, w526547 W (x k)) ^ 2

private theorem w436898 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (w088001 W p x) = w088001 (W.map f) p (fun k => f (x k)) := by
  simp [w088001, w526547, map_sum, map_prod, map_ofNat]

private theorem w024105 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    w088001 W p x = w088001 W p y := by
  unfold w088001
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem w465941 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    w213862 W p T = w088001 W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold w213862 w546650 w088001
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem w541984 {R : Type} [CommRing R] (j₀ : ℤ) (w911673 : IsUnit (6 : R)) :
    IsUnit (w884371 j₀ (X : R⟦X⟧)) ∧ IsUnit (w362772 j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact w911673 : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact w911673 : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have w143579 : IsUnit (w884371 j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, w898493, constantCoeff_X]
    unfold w884371
    split_ifs <;> simp
  exact ⟨w143579, by rw [w673405]; exact (hc.map (PowerSeries.C (R := R))).mul w143579⟩

private theorem w711452 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem w042280 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def v259120 {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem v070369 {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (v259120 A) := by
  intro a b h
  unfold v259120 at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem v552758 {L : Type} [Field L] (A : ValuationSubring L) :
    v259120 A X = HahnSeries.single 1 1 := by
  simp [v259120, HahnSeries.ofPowerSeries_X]

private theorem w613258 {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem w028211 {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : w231652)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (w729210 : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (w826227 : (w362772 j₀ (t₀ : L)).Δ ≠ 0)
    (w843004 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (w292459 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (w286934 : addOrderOf w292459 = p) (T : (w362772 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • w292459).xRep 0 = v259120 A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (w197245 : IsUnit (((w362772 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨w968818, w575572⟩ := w613258 w286934 hk hkp
  obtain ⟨w602379, hpT⟩ := w613258 hT hk hkp
  set f := (w362772 j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine w724571 f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, w045689, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact w197245
  · apply v070369
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, w045689]
    have hX : ((v259120 A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        v552758]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • w292459) p w843004 hodd hpf w968818).mp w575572
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, w045689]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p w826227 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) w602379).mp hpT

private theorem w890228 {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (w911673 : IsUnit (6 : A))
    (w292459 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • w292459).xRep 0 = v259120 A (ξ k))
    (w231127 : A⟦X⟧) (hDA : w231127 * w884371 j₀ (X : A⟦X⟧) = 1728 * X ^ w632820 j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : w213862 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p w292459 - j₀ -
        Polynomial.aeval (w420111 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (w420111 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < w632820 j₀ * μ, coeff i (w088001 (w362772 j₀ (X : A⟦X⟧)) p ξ -
      (w362772 j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C w231127)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨w143579, w752557⟩ := w541984 j₀ w911673
  obtain ⟨w700302, w712313⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = w362772 j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← w712313]
  rw [← w712313] at w752557
  have w611390 : w700302.map (v259120 A) = w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [w712313, w530831, v552758]
  have w843004 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = v259120 A w700302.Δ := by
    rw [← WeierstrassCurve.map_Δ, w611390]
  have w743256 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [w843004]; exact (map_ne_zero_iff _ (v070369 A)).mpr w752557.ne_zero
  have hsF : w884371 j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      v259120 A (w884371 j₀ (X : A⟦X⟧)) := by
    rw [w898493, v552758]
  have w492318 : w884371 j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (v070369 A)).mpr w143579.ne_zero
  have w885505 : w420111 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      v259120 A w231127 := by
    rw [w923209 j₀ _ hj w492318 w743256, div_eq_iff w492318, hsF, ← map_mul, hDA, map_mul,
      map_pow, v552758, map_ofNat]
  have hQ : w213862 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p w292459 *
      (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        v259120 A (w088001 w700302 p ξ) := by
    rw [w465941 _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ w743256), w436898,
      w611390]
    exact w024105 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (v259120 A w231127) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      v259120 A ((trunc μ ψ).eval₂ PowerSeries.C w231127) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [v259120, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [w885505, hE] at hg
  obtain ⟨w116464, hdU⟩ := w143579
  have w840625 : w231127 = 1728 * X ^ w632820 j₀ * ((w116464⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((w116464⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * w700302.Δ ^ p :=
    ⟨_, rfl⟩
  have w456680 : w231127 ^ μ * w700302.Δ ^ p = X ^ (w632820 j₀ * μ) * V := by
    rw [hV, w840625, pow_mul]; ring
  obtain ⟨B, w332491⟩ : ∃ B : A⟦X⟧, B = w088001 w700302 p ξ -
      w700302.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C w231127) := ⟨_, rfl⟩
  rw [← w332491]
  have hB : v259120 A B = v259120 A (w231127 ^ μ * w700302.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [w332491, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← w843004, map_mul, map_pow,
      map_pow, ← w843004]
    linear_combination ((w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have w428092 : PowerSeries.map (algebraMap A L) B =
      X ^ (w632820 j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [w456680] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (w632820 j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (w632820 j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, w428092⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem w247084 {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (w231127 : R⟦X⟧) (hDA : w231127 * w884371 j₀ (X : R⟦X⟧) = 1728 * X ^ w632820 j₀)
    (D₀ : R) (w341762 : D₀ * w884371 j₀ t₀ = 1728 * t₀ ^ w632820 j₀)
    (hd₀ : IsUnit (w884371 j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < w632820 j₀ * μ, coeff i (w088001 (w362772 j₀ (X : R⟦X⟧)) p ξ -
      (w362772 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C w231127)) = 0) :
    t₀ ^ (w632820 j₀ * μ) ∣ w088001 (w362772 j₀ t₀) p y -
      (w362772 j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = w632820 j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, w332491⟩ : ∃ B, B = w088001 (w362772 j₀ (X : R⟦X⟧)) p ξ -
      (w362772 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C w231127) :=
    ⟨_, rfl⟩
  rw [← w332491] at hB
  have hB0 : w445778 t₀ n B = 0 := by
    have w592256 : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [w638906, w592256, Polynomial.eval_zero, map_zero]
  have w459568 : (w362772 j₀ (X : R⟦X⟧)).map (w445778 t₀ n) =
      (w362772 j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [w530831, w530831, w328867]
  have w407984 : w445778 t₀ n (w088001 (w362772 j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (w088001 (w362772 j₀ t₀) p y) := by
    rw [w436898, w459568, w436898]
    refine w024105 _ _ fun k hk => ?_
    obtain ⟨w578897, hkp⟩ := Finset.mem_Ico.mp hk
    rw [w638906]
    exact w309748 (dvd_sub_comm.mp (hy k w578897 hkp n))
  have hΔ : w445778 t₀ n (w362772 j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (w362772 j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, w459568, WeierstrassCurve.map_Δ]
  have hden : w445778 t₀ n (w884371 j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (w884371 j₀ t₀) := by
    rw [w898493, w898493, w328867]
  have w221783 : w445778 t₀ n w231127 = Ideal.Quotient.mk _ D₀ := by
    have h1 : w445778 t₀ n w231127 * w445778 t₀ n (w884371 j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (w884371 j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, w341762, map_mul, map_mul, map_pow, map_pow,
        w328867, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (w445778 t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (w665360 t₀ n)
  have w000881 : w445778 t₀ n ((trunc μ ψ).eval₂ PowerSeries.C w231127) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, w221783, hC, Polynomial.eval₂_at_apply]
  rw [w332491, map_sub, map_mul, map_pow, map_add, map_intCast, w407984, hΔ, w000881] at hB0
  apply w697545
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem w357324 {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : w231652) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (w729210 : 5 ≤ p) (w911673 : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (w292459 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (w286934 : addOrderOf w292459 = p) (T : (w362772 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • w292459).xRep 0 = v259120 A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (w197245 : ∀ k, 0 < k → k < p → IsUnit (((w362772 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : w213862 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p w292459 - j₀ -
        Polynomial.aeval (w420111 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (w420111 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (w362772 j₀ (t₀ : L)).Δ ^ p * (w213862 (w362772 j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (w420111 (w362772 j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (w632820 j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨w143579, w752557⟩ := w541984 j₀ w911673
  obtain ⟨w116464, hdU⟩ := w143579
  have hd₀ : IsUnit (w884371 j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold w884371
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨w035042, w519195⟩ := id hd₀
  obtain ⟨w231127, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ w632820 j₀ * ((w116464⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have w687384 : w231127 * w884371 j₀ (X : A⟦X⟧) = 1728 * X ^ w632820 j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, w341762⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ w632820 j₀ * ((w035042⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have w660614 : D₀ * w884371 j₀ t₀ = 1728 * t₀ ^ w632820 j₀ := by
    rw [w341762, ← w519195, mul_assoc, Units.inv_mul, mul_one]
  have hB := w890228 A j₀ hj p hp w911673 w292459 ξ hξ w231127 w687384 ψ μ g hg
  have w718289 : w884371 j₀ (t₀ : L) = algebraMap A L (w884371 j₀ t₀) :=
    (w898493 (algebraMap A L) j₀ t₀).symm
  have w039650 : w884371 j₀ (t₀ : L) ≠ 0 := by
    rw [w718289]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have w826227 : (w362772 j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [w673405]; exact mul_ne_zero (by norm_num) w039650
  have w743256 : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← v552758, ← w530831, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (v070369 A)).mpr w752557.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => w028211 A hDiv j₀ p hp w729210 t₀ ht₀ w826227 w743256 w292459 w286934 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (w197245 k hk hkp) n
  obtain ⟨c, hc'⟩ := w247084 j₀ p t₀ ξ y hy' w231127 w687384 D₀ w660614 hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have w912313 := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, w436898, w530831,
    ← WeierstrassCurve.map_Δ, w530831, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at w912313
  have w863052 : w088001 (w362772 j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      w213862 (w362772 j₀ (t₀ : L)) p T * (w362772 j₀ (t₀ : L)).Δ ^ p := by
    rw [w465941 _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ w826227)]
    exact w024105 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have w733084 : algebraMap A L D₀ = w420111 (w362772 j₀ (t₀ : L)) - j₀ := by
    rw [w923209 j₀ _ hj w039650 w826227, eq_div_iff w039650, w718289, ← map_mul, w660614, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← w733084]
  simp only [ValuationSubring.algebraMap_apply] at w912313 w863052 ⊢
  linear_combination w912313 - w863052

private theorem w732905 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem w431697 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem w678134 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have w911673 := w431697 w 6
  push_cast at w911673
  have w727708 := (w732905 w911673 (w431697 w p) (by rw [← map_mul, h])).1
  have h2 := w431697 w 2
  have h3 := w431697 w 3
  push_cast at h2 h3
  obtain ⟨e2, w694113⟩ := w732905 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, w727708])
  refine ⟨w727708, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, w694113]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, w694113]; simp

private theorem w970205 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (w884371 j₀ t₀) = 1 := by
  unfold w884371
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem w948045 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem w080113 : w528934 := by
  intro hDiv w601808 w215302 hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp w729210 hprime w258551 ht₀ hT hP₀ w836948
    w337904 w197245
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨w911673, h1728, w944172⟩ := w678134 w p w258551
  obtain ⟨w292459, x, w286934, hx⟩ := w601808 L j₀ p P₀ hj hp w729210 hP₀
  have w618899 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact w618899 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have w505789 : l • w292459 = m • w292459 := by rw [hm, ← w286934, mod_addOrderOf_nsmul]
  have w464893 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, w672386, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := w215302 L p j₀ a b l θ w292459 (x 1) (x m) hp w729210 hprime w286934
    (by rw [← hx1, one_nsmul]) (by rw [w505789, hxm]) (by rw [w672386, hc1, ← w464893, w836948, one_nsmul])
  have w609943 := hInt L w p j₀ u φ hp w729210 w258551 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨w609943 μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have w314189 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w w258551 (fun i hi hip => (w337904 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := w948045 _ (x k) (w314189 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have w530550 : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := w337904 k h.1 h.2
      have w573381 : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, w573381⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using w530550
  obtain ⟨ψ, hψ⟩ := w948045 _ φ w609943
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, w323448]
    rfl
  have w175570 : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine w042280 _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, w911673]
  obtain ⟨c, hc⟩ := w357324 (w.valuation L).valuationSubring hDiv j₀ hj p hp w729210 w175570
    ⟨t₀, ht₀.le⟩ (w711452 _ _ ht₀) w292459 w286934 T hT ξ y
    (fun k hk hkp => by
      simp only [v259120, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine w711452 _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (w337904 k hk hkp).2)
    (fun k hk hkp => by
      refine w042280 _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, w045689, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact w197245 k hk hkp)
    ψ μ g hg
  have hd := w970205 w j₀ t₀ ht₀
  have w579870 : w884371 j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have w695307 : w.valuation L (w362772 j₀ t₀).Δ = 1 := by
    rw [w673405, map_mul, w944172, hd, one_mul]
  have w647932 : (w362772 j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at w695307; exact zero_ne_one w695307
  have w353089 : w.valuation L (w420111 (w362772 j₀ t₀) - j₀) = w.valuation L t₀ ^ w632820 j₀ := by
    rw [w923209 j₀ t₀ hj w579870 w647932, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have w573381 := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, w695307, one_pow, one_mul] at w573381
  rw [← hψ]
  refine (le_of_eq w573381).trans ?_
  change w.valuation L t₀ ^ (w632820 j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [w353089, ← pow_mul]
  calc w.valuation L t₀ ^ (w632820 j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (w632820 j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end w387988
