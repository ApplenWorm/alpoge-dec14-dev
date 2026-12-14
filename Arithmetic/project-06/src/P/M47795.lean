import P.M75211
import P.M01568
import P.M79669

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888
open w357961.w560388.w574028 (ex)

private theorem w916644 {R : Type} [CommRing R] {r : ℕ} (z : w966525 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : w966525 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : w966525 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem w881052 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem w395012 (hL : w226634) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ w370835 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have w463900 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [w463900] at key
  nlinarith

theorem w302858 : ∀ (_ : w495716) (_ : w226634) (_ : w613604) (_ : w825341)
    (_ : w334696) (_ : w062039) (_ : w654760), w944542 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH w639332 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, w246520, w331628, hnorm, w108215, w062432, w956423⟩ :=
    hP F q G H a b hG hH w639332 hb hab hh
  set Y := eval ![x, y] (w051846 j G) with w850221
  obtain ⟨β, ζ, s₀, w082500, hs₀, w782281, w245584, w893121⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, w942961, w786353, hlu, w169184, w169087, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have w774950 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have w018247 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) w774950
  have w667744 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    w881052 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, w426058, w536259⟩ := hS F β ζ s₀ (x ^ K * ψ) w082500 w018247 w667744
  obtain ⟨s', t', M, w358853, w646646, w104236, hlt', w091296⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have w922451 : w351061.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ w370835 x :=
    w395012 hL x hx0 _ fun w => (hw w).2
  have hlφ : w370835 (x ^ K * ψ) = K * w370835 x + w370835 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) w774950).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have w275597 : w168457 (x ^ K * ψ) ≤ K * w168457 x + w168457 ψ := by
    linarith [(w439130.F.w220073 F (x ^ K) ψ).1, w439130.F.w788719 w439130.F.w220073 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      w582849 := hY
      ne := ⟨hs₀, hn₀, w646646, hx0, w018247⟩
      coeff := w956423
      const := ⟨w782281, w942961, w104236⟩
      value := w108215
      point := ⟨w246520, w331628, w922451⟩
      unit := ⟨w245584, w893121⟩
      w464261 := ?_
      w898368 := ?_
      sizes := ⟨w426058, (by linarith : w168457 ρ' ≤ w168457 β + 3 * w422681 F), w786353, w091296, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [w597723, w916644, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← w850221]
    · rw [← w082500]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr w358853
  · show K * w370835 x + ((1 - 2 / (r : ℝ)) * w370835 Y - w426654 q G a b - w422681 F) ≤
      w370835 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show w168457 (x ^ K * ψ) ≤ K * w168457 x + w370835 Y + r ^ 4 * w422681 F
    linarith

end w439130.w906888.w042895.v999155
