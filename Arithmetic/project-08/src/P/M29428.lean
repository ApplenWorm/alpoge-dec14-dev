module
public import P.M69478

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section w930170

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem w761383 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x * y) = w698702 w x + w698702 w y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem w200908 (x : L) (n : ℕ) : w698702 w (x ^ n) = n * w698702 w x := by
  simp only [w698702, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem w914261 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x / y) = w698702 w x - w698702 w y := by
  simp only [w698702, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem w305458 : w698702 w (0 : L) = 0 := by
  simp [w698702]

private theorem w092171 (n : ℕ) : 0 ≤ w698702 w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold w698702
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem w794645 {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -w698702 w y ≤ 3 * max (-w698702 w C) (-w698702 w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [w698702, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end w930170

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem w794045 (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem w725836 (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem w602729 {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ w012249 p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : w012249 p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold w012249
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one w462571
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem w710789 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    w242384 ρ J (w349535 κ s τ) x = ModularForm.eta τ ^ s * w242384 ρ J (w453003 κ τ) x := by
  simp only [w242384, Finset.sum_apply, w849359, w349535, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem w787207 : w429197 := by
  intro w623020 w887421 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, w245098, w376653⟩ := hz
  obtain ⟨g, hg, w639332⟩ := w887421 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have w701094 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, w305458]
    have h1 := w092171 w p
    have h2 := min_le_left (0 : ℤ) (w698702 w (algebraMap F L (w420111 W)))
    omega
  have w969033 : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [w245098.2.1, w245098.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← w969033]
      exact (map_ne_zero ι).mpr w701094
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, w376653, w710789, w969033, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, w573381, w806057⟩ := w725836 ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨w020152, -⟩ := w623020 p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le w573381 w245098.1
    (by rw [hcoe, map_pow, w245098.2.1]; ring) (by rw [hcoe, w969033]) (by
      intro γ i
      obtain ⟨r, hr⟩ := w602729 ι (IsCyclotomicExtension.zeta_spec p F L) (w639332 γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [w806057, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := w020152 (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [w806057, w806057, w806057] at hle
  have hV := w794045 w hb hle
  have w865456 : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ w701094)
  have w529526 : w698702 w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * w698702 w (p : L) + 24 * w698702 w (z x) - s * w698702 w (algebraMap F L W.Δ) := by
    rw [w914261 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ w701094),
      w761383 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), w200908, w200908, w200908]
    push_cast
    ring
  have w423963 : w698702 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * w698702 w (z x) - (s + 3) * w698702 w (algebraMap F L W.Δ) := by
    rw [w914261 w (pow_ne_zero _ hzx) (pow_ne_zero _ w701094), w200908, w200908, hk]
    push_cast
    ring
  rw [w423963]
  by_cases w148024 : W.c₄ = 0
  · have hj : w698702 w (algebraMap F L (w420111 W)) = 0 := by
      simp [w420111, w148024, w305458]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [w148024]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := w794645 w w865456 w701094 w701094 hV
    rw [w529526, max_self] at h
    rw [hj, min_self]
    linarith
  · have w725841 : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr w148024
    have hj : w698702 w (algebraMap F L (w420111 W)) =
        3 * w698702 w (algebraMap F L W.c₄) - w698702 w (algebraMap F L W.Δ) := by
      rw [w420111, map_div₀, map_pow, w914261 w (pow_ne_zero _ w725841) w701094, w200908]
      push_cast
      ring
    have h := w794645 w w865456 (pow_ne_zero _ w725841) w701094 hV
    rw [w529526, w200908, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * w698702 w (algebraMap F L W.c₄)) (w698702 w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * w698702 w (algebraMap F L W.c₄) - w698702 w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end w439130.v262029.v131027
