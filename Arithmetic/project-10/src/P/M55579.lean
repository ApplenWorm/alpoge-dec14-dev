module
public import P.M84017
public import P.M97056
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065.w639927
open NumberField Module w351061 Filter Height Polynomial

theorem w077611 (w580392 : v786994.w339979) {K : Type} [Field K] [NumberField K] (q : ℚ) :
    ht (q : K) ≤ 2 * ht q := by
  obtain ⟨h0, -, w727006⟩ := w580392.1 K
  have hq : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
    unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  by_cases w190203 : q = 0
  · rw [w190203, Rat.cast_zero, h0]
    exact mul_nonneg zero_le_two ((w580392.1 ℚ).2.2 0 0).1
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg q.num
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply w190203
    rcases hm with h | h <;> simpa using h
  have habs : q.num.natAbs = m := by rcases hm with h | h <;> rw [h] <;> simp
  have hnum : ht ((q.num : ℤ) : K) ≤ Real.log m := by
    rcases hm with h | h <;> rw [h] <;> push_cast
    · exact (w439130.V.v756704.w782458 K m hm0).1
    · rw [(w727006 _ 0).2.2.2.1]; exact (w439130.V.v756704.w782458 K m hm0).1
  have hden : ht ((q.den : K))⁻¹ ≤ Real.log q.den := (w439130.V.v756704.w782458 K q.den q.den_nz).2
  have hmul := (w727006 (q.num : K) ((q.den : K))⁻¹).2.2.1
  have w239942 : Real.log m ≤ Real.log (max m q.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast le_max_left _ _)
  have w667311 : Real.log q.den ≤ Real.log (max m q.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast q.pos) (by exact_mod_cast le_max_right _ _)
  rw [Rat.cast_def, div_eq_mul_inv, hq, habs]
  linarith

theorem w385536 {n : ℤ} {M : ℝ} (hM : 1 ≤ M) (hn : |(n : ℝ)| ≤ M) : ht (n : ℚ) ≤ Real.log M := by
  unfold ht
  rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
  exact max_le hn hM

theorem w451255 {K : Type} [Field K] [CharZero K] {p : ℚ[X]} {d : ℕ} (hp : p.Monic) (hd : p.natDegree = d) (w : K) :
    aeval w p = w ^ d + ∑ k : Fin d, (p.coeff k : K) * w ^ (k : ℕ) := by
  conv_lhs => rw [hp.as_sum]
  rw [hd, Fin.sum_univ_eq_sum_range (fun k => (p.coeff k : K) * w ^ k) d]
  simp [map_sum]

theorem w058735 {K : Type} [Field K] [NumberField K] (v : InfinitePlace K) (x : K) :
    v x ≤ Real.exp (logHeight₁ x) := by
  classical
  have w463900 : Real.log (v x) ≤ logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    have h0 : Real.log (v x) ≤ Real.posLog (v x) := by
      rw [Real.posLog_apply]; exact le_max_right _ _
    have h1 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
      le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
    have h2 : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ v' : InfinitePlace K, v'.mult * Real.posLog (v' x) :=
      Finset.single_le_sum (f := fun v' : InfinitePlace K => (v'.mult : ℝ) * Real.posLog (v' x))
        (fun v' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
    have h3 : 0 ≤ ∑ᶠ w : FinitePlace K, Real.posLog (w x) := finsum_nonneg fun _ => Real.posLog_nonneg
    linarith
  rcases (apply_nonneg v x).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc v x = Real.exp (Real.log (v x)) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.mpr w463900

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

theorem w178439 (w580392 : v786994.w339979) (values : v786994.w189488) (w160621 : w946322 U J fun _ => ℚ)
    (𝔸 : w946322 U J F) : ∃ j : w160621.L →+* 𝔸.L, ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (w160621.val i y : ℚ) := by
  have hex : ∀ y : w160621.L, ∃ x : 𝔸.L, ∀ᶠ i in U, 𝔸.val i x = (w160621.val i y : ℚ) := fun y => by
    obtain ⟨c, hc⟩ := w160621.bounded y
    refine 𝔸.complete (fun i => ((w160621.val i y : ℚ) : F i)) (2 * c) ?_
    filter_upwards [hc] with i hi
    have := w077611 w580392 (K := F i) (w160621.val i y)
    nlinarith
  choose f hf using hex
  have w573381 := values U J F 𝔸
  have hv₀ := values U J (fun _ => ℚ) w160621
  have inj := w573381.2.2.2.2.1
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · apply inj
    filter_upwards [hf 1, w160621.val_one, 𝔸.val_one] with i h1 h2 h3
    simp [h1, h2, h3]
  · intro a b
    apply inj
    filter_upwards [hf (a * b), hf a, hf b, w160621.val_mul a b, 𝔸.val_mul (f a) (f b)] with i h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  · apply inj
    filter_upwards [hf 0, hv₀.1 0, w573381.1 0] with i h1 h2 h3
    simp only [Rat.cast_zero] at h2 h3
    simp [h1, h2, h3]
  · intro a b
    apply inj
    filter_upwards [hf (a + b), hf a, hf b, w160621.val_add a b, 𝔸.val_add (f a) (f b)] with i h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem w949067 (values : v786994.w189488) (w160621 : w946322 U J fun _ => ℚ) (𝔸 : w946322 U J F)
    (j : w160621.L →+* 𝔸.L) (hj : ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (w160621.val i y : ℚ)) (d : ℕ) (z : 𝔸.L)
    (p : ∀ _ : ℕ, ℚ[X]) (hp : ∀ᶠ i in U, (p i).Monic ∧ (p i).natDegree = d ∧ aeval (𝔸.val i z) (p i) = 0)
    (c : ℝ) (hc : ∀ k, ∀ᶠ i in U, ht ((p i).coeff k) ≤ c * J i) :
    ∃ g : Polynomial w160621.L, g.Monic ∧ g.eval₂ j z = 0 := by
  have hy : ∀ k : Fin d, ∃ y : w160621.L, ∀ᶠ i in U, w160621.val i y = (p i).coeff k := fun k =>
    w160621.complete (fun i => (p i).coeff k) c (hc k)
  choose y hy using hy
  refine ⟨X ^ d + ∑ k : Fin d, C (y k) * X ^ (k : ℕ), monic_X_pow_add (degree_sum_fin_lt y), ?_⟩
  have w573381 := values U J F 𝔸
  let v : Option (Fin d) → 𝔸.L := fun o => o.elim z fun k => j (y k)
  let f : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ k : Fin d, MvPolynomial.X (some k) * MvPolynomial.X none ^ (k : ℕ)
  have hf : eval₂ j z (X ^ d + ∑ k : Fin d, C (y k) * X ^ (k : ℕ)) = MvPolynomial.aeval v f := by
    simp [f, v, eval₂_finsetSum]
  have hyk : ∀ᶠ i in U, ∀ k : Fin d, 𝔸.val i (j (y k)) = ((p i).coeff k : F i) := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [hj (y k), hy k] with i h1 h2
    rw [h1, h2]
  rw [hf]
  apply w573381.2.2.2.2.1
  filter_upwards [w573381.2.2.2.2.2.2.1 _ v f, hyk, hp, w573381.1 0] with i h1 h2 h3 h4
  obtain ⟨w295639, w795580, w432456⟩ := h3
  simp only [Rat.cast_zero] at h4
  rw [h1, h4, ← w432456, w451255 w295639 w795580]
  simp [f, v, h2]

theorem w153105 (w580392 : v786994.w339979) (values : v786994.w189488) (w160621 : w946322 U J fun _ => ℚ)
    (𝔸 : w946322 U J F) (d : ℕ) (w513829 : Tendsto J U atTop) (hd : ∀ i, finrank ℚ (F i) = d) (j : w160621.L →+* 𝔸.L)
    (hj : ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (w160621.val i y : ℚ)) (x : 𝔸.L) :
    ∃ g : Polynomial w160621.L, g.Monic ∧ g.eval₂ j x = 0 := by
  have hv₀ := values U J (fun _ => ℚ) w160621
  choose N w595136 w729679 w697278 using fun i => NumberField.exists_nat_le_mulHeight₁ (𝔸.val i x)
  obtain ⟨c, hc⟩ := 𝔸.bounded x
  obtain ⟨c', hc'⟩ : ∃ c', c' = max c 0 := ⟨_, rfl⟩
  have w911698 : 0 ≤ c' := hc' ▸ le_max_right _ _
  have hJ1 : ∀ᶠ i in U, 1 ≤ J i := w513829.eventually_ge_atTop 1
  have w463900 : ∀ i, logHeight₁ (𝔸.val i x) = d * ht (𝔸.val i x) := fun i => by
    have : (0 : ℝ) < d := by rw [← hd i]; exact_mod_cast Module.finrank_pos
    unfold ht; rw [hd i]; field_simp
  have w774704 : ∀ᶠ i in U, d * ht (𝔸.val i x) ≤ d * c' * J i := by
    filter_upwards [hc, hJ1] with i h1 h2
    have h3 : c * J i ≤ c' * J i := mul_le_mul_of_nonneg_right (hc' ▸ le_max_left _ _) (by linarith)
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  obtain ⟨ν, hν⟩ := w160621.complete (fun i => (N i : ℚ)) (d * c') (by
    filter_upwards [w774704] with i hi
    have : NeZero (N i) := ⟨w595136 i⟩
    have h1 : ht ((N i : ℕ) : ℚ) = Real.log (N i) := by
      unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_natCast]
    have h2 : Real.log (N i) ≤ logHeight₁ (𝔸.val i x) := by
      rw [logHeight₁_eq_log_mulHeight₁]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (w595136 i)) (w729679 i)
    rw [w463900] at h2
    show ht ((N i : ℕ) : ℚ) ≤ d * c' * J i
    rw [h1]; linarith)
  obtain ⟨z, w080598⟩ : ∃ z, z = j ν * x := ⟨_, rfl⟩
  have hz : ∀ᶠ i in U, 𝔸.val i z = (N i : F i) * 𝔸.val i x := by
    filter_upwards [𝔸.val_mul (j ν) x, hj ν, hν] with i h1 h2 h3
    rw [w080598, h1, h2, h3]
    simp
  let w : ∀ i, F i := fun i => (N i : F i) * 𝔸.val i x
  have w823039 : ∀ i, IsIntegral ℚ (w i) := fun i => .of_finite ℚ _
  let p : ℕ → ℚ[X] := fun i => minpoly ℚ (w i) * X ^ (d - (minpoly ℚ (w i)).natDegree)
  have w527694 : ∀ i, (p i).Monic := fun i => (minpoly.monic (w823039 i)).mul (monic_X_pow _)
  have hpd : ∀ i, (p i).natDegree = d := fun i => by
    have hle := minpoly.natDegree_le (A := ℚ) (w i)
    rw [hd i] at hle
    simp only [p]
    rw [(minpoly.monic (w823039 i)).natDegree_mul (monic_X_pow _), natDegree_X_pow]
    omega
  have hch : (1 : ℝ) ≤ d.choose (d / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  let M : ℕ → ℝ := fun i => Real.exp (2 * (d * c' * J i)) ^ d * (d.choose (d / 2) : ℝ)
  have w639332 : ∀ᶠ i in U, ∀ n, ht ((minpoly ℚ (w i)).coeff n) ≤ Real.log (M i) := by
    filter_upwards [w774704, hJ1] with i hi hJi
    intro n
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (w697278 i)
    have hpos : 0 ≤ d * c' * J i := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w911698) (by linarith)
    have hB : ∀ φ : F i →+* ℂ, ‖φ (w i)‖ ≤ Real.exp (2 * (d * c' * J i)) := by
      intro φ
      have h1 : ‖φ (𝔸.val i x)‖ ≤ Real.exp (d * ht (𝔸.val i x)) := by
        have := w058735 (InfinitePlace.mk φ) (𝔸.val i x)
        rwa [InfinitePlace.apply, w463900 i] at this
      have h2 : (N i : ℝ) ≤ Real.exp (d * ht (𝔸.val i x)) := by
        rw [← w463900 i, logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos _)]
        exact w729679 i
      have h3 : Real.exp (d * ht (𝔸.val i x)) ≤ Real.exp (d * c' * J i) := Real.exp_le_exp.mpr hi
      simp only [w, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      calc (N i : ℝ) * ‖φ (𝔸.val i x)‖ ≤ Real.exp (d * c' * J i) * Real.exp (d * c' * J i) :=
            mul_le_mul (h2.trans h3) (h1.trans h3) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (d * c' * J i)) := by rw [← Real.exp_add]; ring_nf
    have w700477 := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hB n
    have hmax : max (Real.exp (2 * (d * c' * J i))) 1 = Real.exp (2 * (d * c' * J i)) :=
      max_eq_left (Real.one_le_exp (by linarith))
    rw [hmax, hd i, heq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at w700477
    rw [heq, coeff_map, eq_intCast]
    refine w385536 ?_ w700477
    have : 1 ≤ Real.exp (2 * (d * c' * J i)) ^ d := one_le_pow₀ (Real.one_le_exp (by linarith))
    show 1 ≤ Real.exp (2 * (d * c' * J i)) ^ d * (d.choose (d / 2) : ℝ)
    nlinarith
  have hl : 0 ≤ Real.log (d.choose (d / 2) : ℝ) := Real.log_nonneg hch
  have hcp : ∀ k, ∀ᶠ i in U, ht ((p i).coeff k) ≤ (2 * d * (d * c') + Real.log (d.choose (d / 2))) * J i := by
    intro k
    filter_upwards [w639332, hJ1] with i hi hJi
    have hM : Real.log (M i) = d * (2 * (d * c' * J i)) + Real.log (d.choose (d / 2)) := by
      simp only [M]
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_exp]
    have h5 := mul_le_mul_of_nonneg_left hJi hl
    have hbound : Real.log (M i) ≤ (2 * d * (d * c') + Real.log (d.choose (d / 2))) * J i := by
      rw [hM]; nlinarith
    simp only [p]
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (hi _).trans hbound
    · rw [(w580392.1 ℚ).1]
      refine mul_nonneg (add_nonneg ?_ hl) (by linarith)
      exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) w911698)
  obtain ⟨g, hg, w101753⟩ := w949067 values w160621 𝔸 j hj d z p (by
      filter_upwards [hz] with i hi
      refine ⟨w527694 i, hpd i, ?_⟩
      rw [hi]
      simp [p, w, minpoly.aeval]) _ hcp
  have w221587 : ν ≠ 0 := by
    rintro rfl
    obtain ⟨i, h1, h2⟩ := (hν.and (hv₀.1 0)).exists
    simp only [Rat.cast_zero] at h2
    rw [h2] at h1
    exact w595136 i (by exact_mod_cast h1.symm)
  let : Algebra w160621.L 𝔸.L := j.toAlgebra
  have hzi : IsIntegral w160621.L z := ⟨g, hg, w101753⟩
  have hx : x = algebraMap w160621.L 𝔸.L ν⁻¹ * z := by
    rw [RingHom.algebraMap_toAlgebra, w080598, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w221587, map_one, one_mul]
  have hxi : IsIntegral w160621.L x := by
    rw [hx]
    exact isIntegral_algebraMap.mul hzi
  obtain ⟨g', hg', w659693⟩ := hxi
  exact ⟨g', hg', w659693⟩

end w439130.V.w564828.v879065.w639927

namespace w439130.V.w564828.v879065
open w639927

theorem w179621 : w639927 := by
  intro w580392 values U J F _ _ d w160621 𝔸 w513829 hd
  obtain ⟨j, hj⟩ := w178439 w580392 values w160621 𝔸
  exact ⟨j, hj, w153105 w580392 values w160621 𝔸 d w513829 hd j hj⟩

end w439130.V.w564828.v879065
