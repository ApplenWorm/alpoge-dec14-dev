import Mathlib
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace w756626.K.w704041

variable {ι κ σ B : Type} [CommRing B]
abbrev w337609 (c : ι → B) : MvPolynomial ι ℤ →ₐ[ℤ] B := aeval c
theorem w806466 (ξ : κ → B) (F : ι → MvPolynomial κ ℤ) (H : MvPolynomial ι ℤ) : w337609 ξ (aeval F H) = w337609 (fun i => w337609 ξ (F i)) H :=
  comp_aeval_apply F (w337609 ξ) H
theorem w830206 [Fintype ι] (f : ι → B) : w337609 f (∑ i, X i) = ∑ i, f i ∧ w337609 f (∏ i, X i) = ∏ i, f i := by simp
theorem w855200 (f : ι → MvPolynomial κ B) (H : MvPolynomial ι ℤ) {d : ℕ} (h : ∀ i, (f i).totalDegree ≤ d) :
    (w337609 f H).totalDegree ≤ H.totalDegree * d := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : B →+* MvPolynomial κ B), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.mul_le_mul_right d (le_totalDegree hm)))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))
theorem w605812 (c : ι → B) (R : MvPolynomial (κ ⊕ ι) ℤ) (m : κ →₀ ℕ) :
    (w337609 (Sum.elim X fun n => algebraMap B (MvPolynomial κ B) (c n)) R).coeff m = w337609 c ((sumAlgEquiv ℤ κ ι R).coeff m) := by
  have : w337609 (Sum.elim X fun n => algebraMap B (MvPolynomial κ B) (c n)) R = map (w337609 c).toRingHom (sumAlgEquiv ℤ κ ι R) := by
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; cases i <;> simp
  rw [this, coeff_map]
  rfl
theorem v592540 (P : MvPolynomial σ B) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree ∧ ∀ m, (pderiv i P).coeff m = 0 ∨
    ∃ m', ∃ n ≤ P.totalDegree, (pderiv i P).coeff m = w337609 (fun _ : Unit => P.coeff m') (X () * C (n : ℤ)) := by
  have k : ∀ m, (pderiv i P).coeff m ≠ 0 → (m.sum fun _ e => e) + 1 ≤ P.totalDegree := fun m h => by
    rw [coeff_pderiv] at h
    have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul h))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  refine ⟨Finset.sup_le fun m h => Nat.le_of_succ_le (k m (mem_support_iff.1 h)), fun m => or_iff_not_imp_left.2 fun h =>
    ⟨m + .single i 1, m i + 1, le_trans (Nat.add_le_add_right (Finsupp.le_degree i m) 1) (k m h), by simp [coeff_pderiv]⟩⟩
theorem v926915 (P : MvPolynomial σ B) (e : ℕ) : (homogeneousComponent e P).totalDegree ≤ P.totalDegree :=
  totalDegree_le_of_support_subset fun m h => by
    rw [mem_support_iff] at h ⊢
    rw [coeff_homogeneousComponent] at h
    exact fun z => h (by rw [z, ite_self])
theorem w273118 {R : Type} [CommRing R] (φ : R →+* B) (P : MvPolynomial σ R) : (map φ P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset φ P)
theorem w897042 (f : σ → κ) (P : MvPolynomial σ B) : rename f P = bind₁ (fun i => X (f i)) P :=
  AlgHom.congr_fun (algHom_ext fun i => by simp) P
theorem w869139 (c : σ → B) (P : MvPolynomial σ B) : (bind₁ (fun i => C (c i)) P : MvPolynomial κ B).coeff 0 = aeval c P := by
  rw [show (bind₁ (fun i => C (c i)) P : MvPolynomial κ B) = C (aeval c P) from aeval_algebraMap_apply _ c P, coeff_zero_C]
theorem w972207 (q : ℤ) : (X () - C q : MvPolynomial Unit ℤ) ≠ 0 := fun h => by simpa using congrArg (eval fun _ => q + 1) h
theorem w230500 (H : MvPolynomial σ ℤ) (m : σ →₀ ℕ) : (H.coeff m).natAbs ≤ ∑ a ∈ H.support, (H.coeff a).natAbs := by
  by_cases h : m ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.1 h]
theorem w269268 {R : Type} [CommRing R] [IsDomain B] (φ : R →+* B) (β : B) (n : β ≠ 0) (q : Polynomial R) (o : q ≠ 0)
    (e : q.eval₂ φ β = 0) : ∃ j, q.coeff j ≠ 0 ∧ β ∣ φ (q.coeff j) := by
  obtain ⟨r, h, d⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q o 0
  rw [map_zero, sub_zero] at h d
  generalize q.rootMultiplicity 0 = j at h
  subst h
  have c := Polynomial.coeff_X_pow_mul r j 0
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_eq_zero_iff_left (pow_ne_zero _ n),
    ← r.divX_mul_X_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at e
  exact ⟨_, c ▸ mt Polynomial.X_dvd_iff.2 d, c ▸ ⟨-r.divX.eval₂ φ β, by linear_combination e⟩⟩
theorem w857491 {α β : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) (f : Set α → β) {T : Set β} (e : ∀ b ∈ T, ∃ t ⊆ S, b = f t) :
    T.encard ≤ (2 ^ n : ℕ) := by
  classical
  lift S to Finset α using Set.finite_of_encard_le_coe h
  have : T ⊆ ↑(S.powerset.image fun t : Finset α => f t) := fun b k => by
    obtain ⟨t, a, rfl⟩ := e b k
    lift t to Finset α using S.finite_toSet.subset a
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 a))
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
  refine (Set.encard_le_encard this).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact Finset.card_image_le.trans ((Finset.card_powerset S).trans_le (Nat.pow_le_pow_right two_pos h))
theorem w348245 (k σ : Type) [Field k] : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ι : MvPolynomial σ k →ₐ[k] L),
    Function.Injective ι ∧ AlgebraicIndependent k (ι ∘ X) ∧ ∀ P, aeval (ι ∘ X) P = ι P :=
  have i := IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  ⟨FractionRing (MvPolynomial σ k), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, i,
    (algebraicIndependent_X σ k).map' i, fun P => (comp_aeval_apply X _ P).symm.trans (by rw [aeval_X_left_apply])⟩
end w756626.K.w704041
