import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w022673

open w439130.w705092.w151119

variable {R : Type} [CommRing R]

private lemma w752861 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma w059388 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma w709771 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, w752861]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)

private lemma w120813 (P : Polynomial R) (n : ℕ) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : R)) P).coeff (n : ℤ) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, HahnSeries.single_pow, w752861,
      HahnSeries.single_mul_single, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    simp [eq_comm]

private lemma w338482 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (F : MvPolynomial (Fin 3) R) :
    ∃ a ∈ Algebra.adjoin R {X 0}, ∃ r₁ ∈ (aeval (R := R) X).range, aeval X F = a + X 2 * r₁ := by
  have w356625 : ∀ i, X i ∈ (aeval (R := R) X).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hA : Algebra.adjoin R {X 0} ≤ (aeval (R := R) X).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (w356625 0))
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap R _ c, Subalgebra.algebraMap_mem _ c, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, r₁, hr₁, hpe⟩ := hp
    obtain ⟨a', ha', r₁', hr₁', w221290⟩ := hq
    exact ⟨a + a', add_mem ha ha', r₁ + r₁', add_mem hr₁ hr₁', by rw [map_add, hpe, w221290]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, ha, r₁, hr₁, hpe⟩ := hp
    rw [map_mul, aeval_X, hpe]
    fin_cases i
    · exact ⟨a * X 0, mul_mem ha (Algebra.subset_adjoin rfl), r₁ * X 0, mul_mem hr₁ (w356625 0), by simp; ring⟩
    · exact ⟨a, ha, r₁, hr₁, by simp [h1]⟩
    · exact ⟨0, zero_mem _, a + X 2 * r₁, add_mem (hA ha) (mul_mem (w356625 2) hr₁), by simp; ring⟩

theorem w287316 {X : Fin 3 → R⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (h1 : X 1 = 1)
    (hz : ∀ n ≤ 0, (X 2).coeff n = 0) {N M : ℕ} (hNM : N ≤ M) {e : R⸨X⸩} (he : e ∈ (aeval (R := R) X).range)
    (hu : ∃ u ∈ (aeval (R := R) X).range, 1 - e = X 2 ^ M * u)
    (hw : ∃ w ∈ (aeval (R := R) X).range, X 2 ^ M * e = X 0 ^ M * w)
    (ht : ∃ t ∈ (aeval (R := R) X).range, e * X 2 = X 0 * t) {q : R⸨X⸩} (hq : ∀ n < 0, q.coeff n = 0)
    (hqs : q * X 0 ^ N ∈ (aeval (R := R) X).range) (hqz : q * X 2 ^ M ∈ (aeval (R := R) X).range) :
    q ∈ (aeval (R := R) X).range := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : q = 0 := HahnSeries.ext (funext fun _ => Subsingleton.elim _ _)
    rw [this]
    exact zero_mem _
  set S := (aeval (R := R) X).range with w677583
  have w356625 : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hA : Algebra.adjoin R {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (w356625 0))
  obtain ⟨u, w625383, hu⟩ := hu
  obtain ⟨w, w945463, hw⟩ := hw
  obtain ⟨t, htS, ht⟩ := ht
  have key : ∀ k ≤ M, ∀ r ∈ S, ∃ a ∈ Algebra.adjoin R {X 0}, ∃ t' ∈ S, e * r = e * a + X 0 ^ k * t' := by
    intro k
    induction k with
    | zero => exact fun _ r hr => ⟨0, zero_mem _, e * r, mul_mem he hr, by simp⟩
    | succ k ih =>
      intro hk r hr
      obtain ⟨F, rfl⟩ := hr
      obtain ⟨a₀, ha₀, r₁, hr₁, hF⟩ := w338482 h1 F
      have hF' : (aeval (R := R) X).toRingHom F = a₀ + X 2 * r₁ := hF
      rw [hF']
      obtain ⟨a', ha', t'', ht'', hrec⟩ := ih (by omega) (t * r₁) (mul_mem htS hr₁)
      have w462571 : X 0 ^ (k + 1) * X 0 ^ (M - (k + 1)) = X 0 ^ M := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      refine ⟨a₀ + X 0 * a', add_mem ha₀ (mul_mem (Algebra.subset_adjoin rfl) ha'),
        t'' + X 0 ^ (M - (k + 1)) * (w * u * X 2 * r₁), add_mem ht'' (mul_mem (pow_mem (w356625 0) _)
          (mul_mem (mul_mem (mul_mem w945463 w625383) (w356625 2)) hr₁)), ?_⟩
      linear_combination (e * r₁) * ht + (e * X 2 * r₁) * hu + (u * X 2 * r₁) * hw + X 0 * hrec -
        (w * u * X 2 * r₁) * w462571
  have hsplit : q = e * q + (1 - e) * q := by ring
  rw [hsplit]
  refine add_mem ?_ (by rw [hu, show X 2 ^ M * u * q = u * (q * X 2 ^ M) by ring]; exact mul_mem w625383 hqz)
  obtain ⟨a, ha, t', w875703, w036682⟩ := key N hNM (q * X 0 ^ N) hqs
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := ha
  set Pl := P %ₘ Polynomial.X ^ N
  set w284578 := P /ₘ Polynomial.X ^ N
  have hP : P = Pl + Polynomial.X ^ N * w284578 := (Polynomial.modByMonic_add_div P (Polynomial.X ^ N)).symm
  have w494655 : Polynomial.aeval (X 0) w284578 ∈ S :=
    hA (Polynomial.aeval_mem_adjoin_singleton R (X 0))
  have w913219 : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hs]
      exact le_trans (by simp) HahnSeries.orderTop_single_le
    · simp only [Fin.mk_one, h1, ← HahnSeries.single_zero_one]
      exact HahnSeries.orderTop_single_le
    · exact HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hz j (by exact_mod_cast hj.le)
  have w453131 : ∀ y ∈ S, ((0 : ℤ) : WithTop ℤ) ≤ y.orderTop := by
    rintro y ⟨F, rfl⟩
    exact w709771 w913219 F
  have w922698 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hz j (by exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast hj))
  set m := e * q - e * Polynomial.aeval (X 0) w284578 - t' with hm
  have w800715 : e * Polynomial.aeval (X 0) Pl = X 0 ^ N * m := by
    have h2 := congrArg (Polynomial.aeval (X 0)) hP
    rw [map_add, map_mul, map_pow, Polynomial.aeval_X] at h2
    rw [hm]
    linear_combination -w036682 - e * h2
  have w761839 : ((0 : ℤ) : WithTop ℤ) ≤ q.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hq j (by exact_mod_cast hj)
  have w724199 : ((0 : ℤ) : WithTop ℤ) ≤ m.orderTop := by
    have w162504 := w453131 e he
    have h3 := w453131 _ w494655
    have h4 := w453131 _ w875703
    have w403374 : ((0 : ℤ) : WithTop ℤ) ≤ (e * q).orderTop :=
      le_trans (by simpa using add_le_add w162504 w761839) HahnSeries.orderTop_add_le_mul
    have w839396 : ((0 : ℤ) : WithTop ℤ) ≤ (e * Polynomial.aeval (X 0) w284578).orderTop :=
      le_trans (by simpa using add_le_add w162504 h3) HahnSeries.orderTop_add_le_mul
    rw [hm, sub_sub, sub_eq_add_neg]
    refine le_trans (le_min w403374 ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [HahnSeries.orderTop_neg]
    exact le_trans (le_min w839396 h4) HahnSeries.min_orderTop_le_orderTop_add
  have hPl : Pl = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge n N with hn | hn
    · have w671926 : (X 0 ^ N * m).coeff (n : ℤ) = 0 := by
        refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ HahnSeries.orderTop_add_le_mul)
        have hsN : ((N * 1 : ℤ) : WithTop ℤ) ≤ (X 0 ^ N).orderTop :=
          w059388 (by rw [hs]; exact HahnSeries.orderTop_single_le) N
        exact lt_of_lt_of_le (by rw [← WithTop.coe_add]; exact_mod_cast (by omega : (n : ℤ) < N * 1 + 0))
          (add_le_add hsN w724199)
      have hB : (X 2 ^ M * u * Polynomial.aeval (X 0) Pl).coeff (n : ℤ) = 0 := by
        refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ HahnSeries.orderTop_add_le_mul)
        refine lt_of_lt_of_le ?_ (add_le_add HahnSeries.orderTop_add_le_mul
          (w453131 _ (hA (Polynomial.aeval_mem_adjoin_singleton R (X 0)))))
        refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (w059388 w922698 M) (w453131 u w625383)) le_rfl)
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact_mod_cast (by omega : (n : ℤ) < M * 1 + 0 + 0)
      have he1 : e = 1 - X 2 ^ M * u := by rw [← hu]; ring
      rw [← w800715, he1, sub_mul, one_mul, HahnSeries.coeff_sub, hB, sub_zero, hs] at w671926
      rw [← w120813]
      exact w671926
    · refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _
        (Polynomial.monic_X_pow N)) ?_)
      rw [Polynomial.degree_X_pow]
      exact_mod_cast hn
  have hm0 : m = 0 := by
    have hunit : IsUnit (X 0 ^ N) := by
      refine IsUnit.pow N ⟨⟨X 0, HahnSeries.single (-1) 1, ?_, ?_⟩, rfl⟩ <;>
        simp [hs, HahnSeries.single_mul_single]
    rw [hPl, map_zero, mul_zero] at w800715
    exact (hunit.mul_right_eq_zero).mp w800715.symm
  have heq : e * q = e * Polynomial.aeval (X 0) w284578 + t' := by
    rw [hm] at hm0
    linear_combination hm0
  rw [heq]
  exact add_mem (mul_mem he w494655) w875703

end w439130.w705092.w151119.w438592.v100749.w022673
