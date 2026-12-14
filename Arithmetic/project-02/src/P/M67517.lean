import P.M92195
import P.M17460

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w151119.w725842
open w541206

variable {R : Type} [CommRing R]

private lemma v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma w349136 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : w842588.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy w842588.2 (by omega), mul_zero]

private lemma w420207 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro w842588 hij w713276
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : w842588.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : w842588.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) w713276
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def v878620 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma w397004 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (v878620 φ y).coeff n = φ (y.coeff n) := rfl

private lemma w052043 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = v878620 φ y := rfl

private lemma w101488 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (v878620 φ y) = v878620 φ (LaurentSeries.derivative R y) := by
  ext n
  rw [v544131, w397004, w397004, v544131, map_mul, map_intCast]

private lemma w691788 {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => v878620 φ (v i)) (map φ P) = v878620 φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, w397004, w541206.w752861,
    w541206.w752861, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem w677490 {G : w042895 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : w863326 G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    w863326 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, w168253⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = v878620 φ y := w052043 φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [w691788, h0, map_zero]
  · have hg : ∀ j, w466165 (map φ G) (fun i => v878620 φ (X i)) j = v878620 φ (w466165 G X j) := by
      intro j
      simp only [w466165, pderiv_map]
      exact w691788 φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (v878620 φ (X i)) =
        v878620 φ (LaurentSeries.derivative R (X i)) := fun i => w101488 φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (v878620 φ) (congrFun w168253 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma w741633 {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem w692838 {G : w042895 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : w863326 G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ) :
    (v110816 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = v110816 (Φ ∘ X) ∧
      ∃ ρ', w863326 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, w168253⟩ := h
  have w120671 : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨w882352.w249035 X Φ fun i => (w120671 _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have w038255 := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [v544131, w038255.1 (m + 1) (by omega), mul_zero]
  have w445037 : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [v544131, zero_add, w038255.2]
    simp
  obtain ⟨w653026, w337119⟩ := w120671 ρ hρ
  have w107972 : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [w420207 w653026 hdt, w337119, w445037, mul_comm]
  have hg : ∀ j, w466165 G (Φ ∘ X) j = Φ (w466165 G X j) := fun j => by
    simp only [w466165]
    exact (w741633 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    w439130.w705092.w151119.w438592.w226772.w885059.w218434 hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    w349136 w653026 hdt, ?_, ?_⟩, w107972⟩
  · have := w741633 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (w120671 _ (hc i).2).2.trans (hc i).1
  · exact (w120671 _ (hc i).2).1
  · rw [w107972]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun w168253 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end w439130.w705092.w151119.w725842
