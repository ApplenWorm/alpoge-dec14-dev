module
public import P.M67458
import P.M52950
import P.M12819
import P.M99087
import P.M55831

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w328272 {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem w432326 {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem w324666 (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem w719412 {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have w941284 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero w941284 hx
  have w573381 : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using w941284
    · simpa using haK
  have w713276 : ![(n : 𝓞 K), a] ≠ 0 := fun h => w573381 0 (by rw [h]; simp)
  have w728137 := absNorm_mul_finprod_finitePlace_eq_one w713276
  have w167635 : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr w941284
    rw [w324666, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [w167635]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (w573381 i))
    (FinitePlace.hasFiniteMulSupport w941284), eq_inv_of_mul_eq_one_right w728137]

private theorem w856162 {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem w084744 {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have w828628 : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, w432326,
    w719412 hex hn w828628, w719412 hx hn hna, hrange, w856162]

private theorem w762386 (hB : w819183) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : w321066 (τ y) = w321066 y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := w084744 (RingEquiv.ofBijective τ (w328272 τ)) y
  rw [← this]
  rfl

private theorem w404856 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem w900165 : w663054 := by
  intro K _ _ σ τ hστ a b h ha hb w659569 w514821 hlt
  have hB := w070094
  have w091560 := w930033 hB K
  have w512847 := w326956 hB K
  have hτ : ∀ y : K, w321066 (τ y) = w321066 y := w762386 hB τ
  have hinv : ∀ y : K, w321066 y⁻¹ = w321066 y := fun y => by
    have := w512847 y (-1)
    simpa using this
  have w313712 : w321066 (1 : K) = 0 := by
    have := w512847 (1 : K) 0
    simpa using this
  have w365031 : w321066 (-1 : K) = 0 := by
    have := w512847 (-1 : K) 2
    norm_num [w313712] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with w099048
  set β : K := x + -1 with w499597
  have w909999 : w321066 β ≤ 4 * h + Real.log 2 := by
    have h1 := (w091560 x (-1)).2
    have h2 := (w091560 (a * τ a) (b * τ b)⁻¹).1
    have h3 := (w091560 a (τ a)).1
    have h4 := (w091560 b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [w365031] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have w633376 : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have w319248 : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [w499597, w099048, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have w634911 : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [w319248, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have w814361 : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := w777965 K σ β w814361
  change Real.exp (-((d : ℝ) * w321066 β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with w902749
  have w091250 : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have w787461 : (d : ℝ) * w321066 β ≤ N * Real.log 3 := by
    have w667311 := Real.log_two_lt_d9
    have w491648 := w404856
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [w902749]; push_cast; ring
    rw [hN]
    have : w321066 β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * w321066 β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← w634911, w091250, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg w787461)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with w709570
  have w846707 : 0 < t := by positivity
  have w038255 : t ≤ 1 := by
    rw [w709570, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (w230892 d h : ℝ)) = 1 - t / 2 := by
    rw [w709570, w230892]
    push_cast
    ring
  change A ≤ (1 - 1 / (w230892 d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end w439130.v447140.v804606
