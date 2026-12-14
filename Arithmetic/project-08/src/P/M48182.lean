module
public import P.M59607

@[expose] public section

namespace w387988

open IsDedekindDomain PowerSeries

private theorem w104209 {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w692925 {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, w104209, w104209]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem w311838 {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem w405065 {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem w544074 : w864648 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := w311838 (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have w686547 : t ∈ O := le_of_lt hx
  let w269608 : O := ⟨t, w686547⟩
  let w573916 : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have w720060 : PowerSeries.map O.subtype w573916 = φ := by
    ext n
    simp [w573916]
  set P := PowerSeries.trunc M w573916 with hP
  have w462405 : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval w269608) := by
    rw [← w720060, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype w269608
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases w846707 : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, w846707, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr w846707
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let w752463 : O := ⟨c, hc1⟩
  let w389807 : O := (j₀ : O)
  let w726451 : O := w389807 + w269608
  let w983405 : O := w389807 + P.eval w269608 + w269608 ^ M * w752463
  have w538510 : (w726451 : L) = x := by simp [w726451, w389807, w269608, t]
  have w598112 : (w983405 : L) = y := by
    have e1 : (w983405 : L) = (j₀ : L) + O.subtype (P.eval w269608) + t ^ M * c := by
      simp [w983405, w389807, w752463, w269608]
    rw [e1, ← w462405]
    linear_combination -hc
  have w107972 : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![w726451, w983405] F) := by
    rw [w104209]
    congr 1
    ext i
    fin_cases i
    · simp [w538510]
    · simp [w598112]
  set I : Ideal O := Ideal.span {w269608 ^ M}
  have h1 : MvPolynomial.aeval ![w726451, w983405] F - MvPolynomial.aeval ![w726451, w389807 + P.eval w269608] F ∈ I := by
    apply w692925
    intro i
    fin_cases i
    · change w726451 - w726451 ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change w983405 - (w389807 + P.eval w269608) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![w726451, w389807 + P.eval w269608] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C w389807 + Polynomial.X, Polynomial.C w389807 + P]
    let w440490 : Fin 2 → O⟦X⟧ := ![PowerSeries.C w389807 + PowerSeries.X, PowerSeries.C w389807 + w573916]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval w440490 F := by
      apply w405065
      have w428092 : (PowerSeries.map O.subtype) ∘ w440490 =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [w440490, w389807]
        · simp [w440490, w389807, w720060]
      rw [w104209 (PowerSeries.map O.subtype), w428092]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have w610328 : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - w573916 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := w692925 (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) w440490 (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, w440490]
        · simpa [g, w440490] using w610328) F
    rw [← w104209, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have w000881 : Polynomial.eval w269608 (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![w726451, w389807 + P.eval w269608] F := by
      rw [← Polynomial.coe_evalRingHom, w104209 (Polynomial.evalRingHom w269608)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, w726451, add_comm]
      · simp [g]
    rw [← w000881, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![w726451, w983405] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [w107972, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end w387988
