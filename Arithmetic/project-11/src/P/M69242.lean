import P.M40876

noncomputable section
namespace w403962.w180618
open w439130
open Polynomial D

section w042895
variable {F : Type} [Field F]

def w971576 (f : F[X]) (n : ℕ) : w387038 F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def w484876 (f : F[X]) (n N : ℕ) : (w387038 F)[X] := X ^ N - C (w971576 f n)

theorem w661629 (f : F[X]) (n : ℕ) : (w971576 f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem w458139 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (w971576 f n) = f.eval t := by
  rw [w971576, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem w805530 {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    w971576 f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [w971576] using h

theorem w027097 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (w484876 f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem w806938 (f : F[X]) (n N : ℕ) : (w484876 f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem w100841 (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : w042895 a N (w484876 f (a * N) N) where
  monic := w027097 f _ hN
  deg := w806938 f _ N
  hom i hi := by
    rw [w484876, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | w802658
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (w661629               f _).neg
    · by_cases w999028 : i = N
      · subst w999028
        simp only [ite_true, w802658.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [w999028, w802658.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w987506 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (w484876 f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [w484876, eval₂_sub, w458139 hn]

end w042895

section w075803
variable {F : Type} [Field F] [NumberField F]

private theorem w392037 (x : F) : w351061.ht (-x) = w351061.ht x := by
  unfold w351061.ht; rw [Height.logHeight₁_neg]

private theorem w324144 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w546911 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : v088786 (w971576 f n) = v074802 f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold v088786 v074802 w971576
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem w032294 {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    v152075 (w484876 f n N) ≤ v074802 f := by
  classical
  have hnn : ∀ P : w387038 F, 0 ≤ v088786 P := fun P => Finset.sum_nonneg fun _ _ => w324144 _
  have hsub : (w484876 f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, w484876, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold v152075
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have w459418 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair w459418]
  have hc0 : (w484876 f n N).coeff 0 = -w971576 f n := by
    simp [w484876, coeff_X_pow, w459418]
  have w133564 : (w484876 f n N).coeff N = 1 := by
    simp [w484876, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero w459418.symm).ne']
  have hneg : v088786 (-w971576 f n) = v088786 (w971576 f n) := by
    unfold v088786
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, w392037]
  have w313712 : v088786 (1 : w387038 F) = 0 := by
    unfold v088786
    rw [MvPolynomial.support_one]
    simp [w351061.ht, Height.logHeight₁_one]
  rw [hc0, w133564, hneg, w313712, w546911 hn, add_zero]

end w075803

end w403962.w180618
