import P.M49747
import P.M06605
import P.M13386
import P.M72351

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w738162
open w541206 w541206.v476208

private def v938832 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem v754637 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem v734046 {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem w251377 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : w371391 k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem w657533 {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact w806388 _ a hx

theorem w540423 : w449156 := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, w668656, C, hC, w473734⟩ := w209100.w357707.w607226 cells hA ι (Units.mk0 μ hμ) hι
  have w477261 : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => w657533 hf
  obtain ⟨y, hyA, hyo, w352298, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, w338755, w884877, w147078, w525928⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have w895458 : w371391 (2 * g) y := w251377 hyo w352298
  have w172296 : w371391 (2 * g + 1) z := w251377 (by rw [w884877]) w147078
  have w165899 : y ∈ Algebra.adjoin E (Set.range ι) := w477261 y hyA
  have w737432 : z ∈ Algebra.adjoin E (Set.range ι) := w477261 z w338755
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with w513829
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (v938832 F E), J, y, z, fun a => w668656 a, fun f => ?_, fun m f hf => ?_,
    ⟨w165899, w737432, w895458, w172296, hyv, w525928, w209100.v405209.w568874 cells.w930249.w811665 hg C hC w473734
      w165899 w737432 w895458 w172296⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [w209100.v389074.w218434 hΦ, v754637]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨w564872, w934443⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have w380577 : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [w513829, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have w123077 : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [w380577, hX1 _ (by omega), mul_zero]
    have w632629 : J.coeff 0 = μ := by
      rw [w380577, zero_add, hX2]; simp
    have w462571 : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := v734046 ih.1 w123077
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, w632629, pow_succ]⟩
    obtain ⟨h1, h2⟩ := v734046 w564872 (w462571 m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, w934443, (w462571 m).2]
    simp [mul_comm]

end w439130.w705092.w738162
