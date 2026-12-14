module
public import P.M51505

public section

namespace w439130.v262029.v131027

open UpperHalfPlane ModularForm EisensteinSeries ModularFormClass MvPolynomial Filter Function
  CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace w775784

private noncomputable def w148789 (N : ℕ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | Periodic (f ∘ ofComplex) N ∧ MDiff f ∧ IsBoundedAtImInfty f}
  mul_mem' := fun {_ _} hf hg => ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩
  add_mem' := fun {_ _} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  algebraMap_mem' c := ⟨fun _ => rfl, mdifferentiable_const, atImInfty.const_boundedAtFilter c⟩

private lemma v205541 {N : ℕ} (hN : 1 ≤ N) {f : ℍ → ℂ} (hf : f ∈ w148789 N) :
    AnalyticAt ℂ (cuspFunction N f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hN) hf.1 hf.2.1 hf.2.2

private noncomputable def w004213 (N : ℕ) (hN : 1 ≤ N) : w148789 N →ₐ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion N f
  map_one' := qExpansion_one _
  map_mul' f g := qExpansion_mul (v205541 hN f.2) (v205541 hN g.2)
  map_zero' := qExpansion_zero _
  map_add' f g := qExpansion_add (v205541 hN f.2) (v205541 hN g.2)
  commutes' c := by
    have h : ((algebraMap ℂ (w148789 N) c : w148789 N) : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
      ext; simp
    rw [h, qExpansion_smul (v205541 hN (w148789 N).one_mem), qExpansion_one,
      Algebra.algebraMap_eq_smul_one]

private lemma w219833 {N : ℕ} {J : Type} (G : J → w148789 N) (R : MvPolynomial J ℂ) :
    ((aeval G R : w148789 N) : ℍ → ℂ) = aeval (fun j => (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (w148789 N).val R

private lemma w498404 {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → w148789 N)
    (R : MvPolynomial J ℂ) :
    qExpansion N ((aeval G R : w148789 N) : ℍ → ℂ) = aeval (fun j => qExpansion N (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (w004213 N hN) R

private lemma v259204 {J : Type} (σ : ℂ →+* ℂ) (a : J → PowerSeries ℂ) (R : MvPolynomial J ℂ) :
    PowerSeries.map σ (aeval a R) = aeval (fun j => PowerSeries.map σ (a j)) (R.map σ) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma w626619 {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → w148789 N)
    (σ : ℂ →+* ℂ) (f : J → J)
    (hG : ∀ j, qExpansion N (G (f j) : ℍ → ℂ) = PowerSeries.map σ (qExpansion N (G j : ℍ → ℂ)))
    (R : MvPolynomial J ℂ) (hR : aeval (fun j => (G j : ℍ → ℂ)) R = 0) :
    aeval (fun j => (G j : ℍ → ℂ)) (rename f (R.map σ)) = 0 := by
  have hF : qExpansion N ((aeval G (rename f (R.map σ)) : w148789 N) : ℍ → ℂ) = 0 := by
    rw [w498404 hN, aeval_rename]
    simp only [comp_def, hG]
    rw [← v259204, ← w498404 hN, w219833, hR, qExpansion_zero, map_zero]
  rw [← w219833]
  have hmem := (aeval G (rename f (R.map σ))).2
  exact (UpperHalfPlane.qExpansion_eq_zero_iff (by exact_mod_cast hN) hmem.1 hmem.2.1 hmem.2.2).1 hF

private lemma w215336 (N : ℕ) {w : ℤ} (f : ModularForm 𝒮ℒ w) : (f : ℍ → ℂ) ∈ w148789 N :=
  ⟨by simpa using (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL).nat_mul N, holo f,
    bdd_at_infty f⟩

private lemma w300507 (N : ℕ) :
    (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [AddSubgroup.mem_zmultiples]

private lemma w180422 {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm (Gamma N) w) :
    (f : ℍ → ℂ) ∈ w148789 N := by
  have : Fact (IsCusp OnePoint.infty (Gamma N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma N : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods (by exact_mod_cast hN)
      (w300507 N)⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f (w300507 N), holo f, bdd_at_infty f⟩

private lemma w365367 {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm 𝒮ℒ w)
    (m : ℕ) : (qExpansion N f).coeff m = if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem := w215336 N f
  refine (UpperHalfPlane.qExpansion_coeff_unique (f := f) (c := fun m => if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0)
    hN' (v205541 hN hmem) (fun τ => ?_) m).symm
  have hq : Periodic.qParam N (τ : ℂ) ^ N = Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have w595136 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp
  have h1 := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL τ
  rw [← (show Injective (fun n : ℕ => N * n) from fun a b h => Nat.eq_of_mul_eq_mul_left hN h).hasSum_iff]
  · convert h1 using 1
    ext n
    simp [Nat.mul_div_cancel_left n (show 0 < N by omega), pow_mul, hq]
  · intro m hm
    have : ¬ N ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [this]

private lemma w853661 {k : ℕ} (hk : 3 ≤ k) (w759457 : Even k) (m : ℕ) :
    ∃ r : ℚ, (qExpansion 1 (E hk)).coeff m = r := by
  rw [E_qExpansion_coeff hk w759457 m]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m), by push_cast; ring⟩

private lemma w390800 {N : ℕ} (hN : 1 ≤ N) (σ : ℂ →+* ℂ) {k : ℕ} (hk : 3 ≤ k) (w759457 : Even k) :
    PowerSeries.map σ (qExpansion N (E hk)) = qExpansion N (E hk) := by
  ext m
  rw [PowerSeries.coeff_map, w365367 hN]
  split_ifs
  · obtain ⟨r, hr⟩ := w853661 hk w759457 (m / N)
    rw [hr, map_ratCast]
  · exact map_zero σ

private lemma w367254 {J : Type} (w : J → ℕ) (G : J → ℍ → ℂ) (S : MvPolynomial J ℂ) (τ : ℍ)
    (μ : ℂ) : aeval (fun j (x : ℍ × ℂ) => x.2 ^ w j * G j x.1) S (τ, μ) =
      aeval G (aeval (fun j => C (μ ^ w j) * X j) S) τ := by
  induction S using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma w323697 {J : Type} (w : J → ℕ) (f : J → J) (hf : ∀ j, w (f j) = w j)
    (σ : ℂ ≃+* ℂ) (μ : ℂ) (S : MvPolynomial J ℂ) :
    aeval (fun j => C (μ ^ w j) * X j) (rename f (S.map (σ : ℂ →+* ℂ))) =
      rename f ((aeval (fun j => C (σ.symm μ ^ w j) * X j) S).map (σ : ℂ →+* ℂ)) := by
  induction S using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.map_C, rename_C, aeval_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp only [map_mul, map_pow, MvPolynomial.map_X, rename_X, aeval_X, MvPolynomial.map_C, rename_C,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hf]

end w775784

open w775784 in
theorem w793067 : w775784 := by
  intro N ι _ k g σ u hN hk hσ P hP
  let w : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]
  let G : ι ⊕ Fin 2 → w148789 N := Sum.elim (fun i => ⟨g i, w180422 hN (g i)⟩)
    ![⟨E₄, w215336 N E₄⟩, ⟨E₆, w215336 N E₆⟩]
  have hgen : w022650 k (fun i => g i) = fun j x => x.2 ^ w j * (G j : ℍ → ℂ) x.1 := by
    funext j x
    rcases j with i | t
    · rfl
    · fin_cases t <;> rfl
  have hw : ∀ j, w (Sum.map u id j) = w j := by
    rintro (i | t) <;> simp [w, hk]
  have hG : ∀ j, qExpansion N (G (Sum.map u id j) : ℍ → ℂ) =
      PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (G j : ℍ → ℂ)) := by
    rintro (i | t)
    · ext m
      simp [G, hσ]
    · fin_cases t
      · exact (w390800 hN _ (by norm_num) (by decide)).symm
      · exact (w390800 hN _ (by norm_num) (by decide)).symm
  rw [hgen] at hP ⊢
  funext ⟨τ, μ⟩
  rw [w367254, w323697 w _ hw]
  have hR : aeval (fun j => (G j : ℍ → ℂ)) (aeval (fun j => C (σ.symm μ ^ w j) * X j) P) = 0 := by
    funext τ'
    rw [← w367254, hP]
    rfl
  rw [w626619 hN G _ _ hG _ hR]
  rfl

end w439130.v262029.v131027
