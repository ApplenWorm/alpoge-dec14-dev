import P.M97681
import P.M77753

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

private lemma w604957 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma w333001 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma w050191 {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : w923389 m p 0) :
    w923389 m (aeval f p) 0 := by
  intro ν hν
  simp only [w333001]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have w795580 : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [w333001] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma w039870 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma w478301 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma w071823 (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def w816385 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma w375824 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (w816385 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [w816385, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma w624385 (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (w816385 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end w090445

section w262670
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma w566055 : 0 < w640820 F := by
  unfold w640820
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma w220405 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma w409602 (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ w640820 F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, w573381, w337904⟩ :=
    w796002 F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp w573381
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := w337904 w
  rwa [he] at h

private lemma w030674 {γ : 𝓞 F} {β : ℝ} (hβ : w640820 F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : w640820 F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (w881864 w _) w566055.le).trans hβ

private lemma w319761 (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : w640820 F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := w409602 γ hγ c 0
  refine ⟨t, w220405 _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (w030674 hβ w)

private lemma w853522 (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : w640820 F * house (γ : F) ≤ Real.exp β) (w393177 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := w409602 γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have w337904 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((w030674 hβ w).trans (Real.exp_le_exp.mpr w393177))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end w262670

theorem w359821 : w669695 := by
  intro F _ _ r m s i₁ i₂ γ β A hm w713276 hγ w560890 w745081 hβ w393177
  choose a₀ P₀ hP₀ using w745081
  choose τ hτ using w319761 γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := w853522 γ hγ hβ w393177 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    w576920 s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else w816385 (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => w816385 (g i) m (fun c => -τ c)
  have w423175 : ∀ i, w923389 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, w333001]
  have hg2 : ∀ i, w923389 2 (g i) 0 := fun i => w050191 L' (w478301 i₁ a) (w423175 i)
  have w859586 : ∀ i, aeval L (g i) = q i := fun i => w071823 i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → w923389 m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, w375824,
      w333001]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have w623877 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := w623877
            w256299 := ?_
            w079752 := ?_
            w517867 := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i w264240
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, w264240, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ w713276.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, w624385 _ (by omega) _⟩
      rw [w375824]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, w375824]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := w560890 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := w050191 L (w039870 i₁ a) (hD i hi)
    have w036682 : w423388 i₁ a h i = w576920 s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : w423388 i₁ a h i = L i + aeval L (h i) := by
        simp [w423388, L]
      rw [e1, map_sub, map_sub, w859586, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : w576920 s (P₀ i + P') = w576920 s (P₀ i) + w576920 s P' := by
      simp [w576920, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [w333001] at h0
    rw [e2, w036682, coeff_sub, w604957, w604957, hP' ν hν, h0, sub_zero]

theorem w364164 : w669695 := w359821

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def v692533 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma w993842 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ v692533 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma w919380 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    w923389 m p q ↔ p - q ∈ v692533 R r m := by
  simp only [w923389, w993842, coeff_sub, sub_eq_zero]

private lemma w711748 {k l : ℕ} (w794563 : k ≤ l) : v692533 R r l ≤ v692533 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ w794563)

private lemma w123968 (p : MvPolynomial (Fin r) R) : p ∈ v692533 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma w383110 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ v692533 R r k) (hq : q ∈ v692533 R r l) : p * q ∈ v692533 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma w573342 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ v692533 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma w831110 {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma w904401 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k)
    (n : ℕ) : p ^ n ∈ v692533 R r (n * k) := by
  induction n with
  | zero => simpa using w123968 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact w383110 ih hp

private lemma w893097 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ v692533 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w123968 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := w904401 (hA j) (d j)
    rw [mul_one] at h
    exact w383110 h ih

private lemma w626409 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ v692533 R r k) : bind₁ A p ∈ v692533 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (w711748 ?_ (w893097 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma w663754 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ v692533 R r 1) (hx : x ∈ v692533 R r 1) (hax : a - x ∈ v692533 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ v692533 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (w711748 ?_ (w383110 hax (w904401 ha n)))
      (w711748 ?_ (w383110 hx ih)) <;> omega

private lemma w635320 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ v692533 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := w663754 (hA j) (w573342 j) (w611673 j) (d j)
    have h2 := w904401 (w573342 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (w711748 ?_ (w383110 h1 (w893097 hA s d)))
      (w711748 ?_ (w383110 h2 ih)) <;> omega

private lemma w894260 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k) :
    bind₁ A p - p ∈ v692533 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (w711748 ?_ (w635320 hA w611673 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma w280561 {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def w316019 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma w312100 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    w316019 A p = p - bind₁ A p := rfl

private lemma w375077 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k) (n : ℕ) :
    (w316019 A ^ n) p ∈ v692533 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, w312100, ← neg_sub, ← add_assoc]
    exact neg_mem (w894260 hA w611673 ih)

private def w860325 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, w316019 A ^ n) (X i)

private lemma w102364 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (i : Fin r) : w860325 A m i ∈ v692533 R r 1 := by
  rw [w860325, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    w711748 (by omega) (w375077 hA w611673 (w573342 i) n)

private lemma w181615 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (w860325 A m i) - X i ∈ v692533 R r m := by
  have key := mul_neg_geom_sum (w316019 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - w316019 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [w860325, h, sub_sub_cancel_left]
  simpa using neg_mem (w375077 hA w611673 (w123968 (X i)) m)

private lemma w559958 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (w860325 A m) y) - y ∈ v692533 R r m := by
  have h := w280561 (A := fun i => bind₁ A (w860325 A m i)) (B := X)
    (w181615 hA w611673 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma w284514 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ v692533 R r m) : x ∈ v692533 R r m := by
  suffices ∀ k ≤ m, x ∈ v692533 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => w123968 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (w711748 hk hx)
      (w894260 hA w611673 (ih (by omega)))

private lemma w801574 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (w860325 A m) (bind₁ A y) - y ∈ v692533 R r m := by
  refine w284514 hA w611673 ?_
  rw [map_sub]
  exact w559958 hA w611673 m (bind₁ A y)

private def w381272 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma w327487 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (w381272 i₁ a) (bind₁ (w381272 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (w381272 i₁ a) (w381272 i₁ (-a) i)) = X := by
    funext i
    simp only [w381272, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma w793788 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    w381272 i₁ a j ∈ v692533 R r 1 :=
  Ideal.sub_mem _ (w573342 j) (Ideal.mul_mem_left _ _ (w573342 i₁))

private lemma w856520 (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (w423388 i₁ a h) η = bind₁ (w381272 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem w176430 : w762422 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ v692533 R r 2 := fun i => by simpa using w919380.1 (hh i)
  have w783819 : ∀ i, F i - X i ∈ v692533 R r 2 := fun i => by simpa [hF] using h2 i
  have w203289 : ∀ i, F i ∈ v692533 R r 1 := fun i =>
    Ideal.add_mem _ (w573342 i) (w711748 (by omega) (h2 i))
  have hΨ := w102364 w203289 w783819 m
  refine ⟨fun i => bind₁ (w860325 F m) (w381272 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact w831110 (w626409 hΨ (w793788 i₁ (-a) i))
  · exact w831110 (w626409 (w793788 i₁ a) (w203289 i))
  · have e := w327487 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [w919380, w856520, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact w801574 w203289 w783819 m η
  · have key := w626409 (w793788 i₁ a)
      (w559958 w203289 w783819 m (bind₁ (w381272 i₁ (-a)) η))
    rw [map_sub, w327487 ha] at key
    rw [w919380, w856520, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end w439130.w906888

end
