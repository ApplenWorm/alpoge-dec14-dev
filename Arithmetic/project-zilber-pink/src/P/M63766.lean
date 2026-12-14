import P.M09199
import P.M91952
import P.M98524

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace w399838.w788649
open MvPolynomial Matrix
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R k : ℕ}

theorem w114856 {L : Type} [Field L] [Algebra ℚ L] (x : σ → L) {b : MvPolynomial σ ℚ} (z : aeval x b ≠ 0) (n : Fintype.card σ ≤ R) (d : b.totalDegree ≤ R)
    {y : MvPolynomial (Option σ) ℚ} (h : y.totalDegree ≤ k) : ∃ c : MvPolynomial σ ℚ, c.totalDegree ≤ R * k + R * k ∧
      aeval x c = aeval x b ^ k * aeval (fun o => o.elim (aeval x b)⁻¹ x) y := by
  have l : ∀ m ∈ y.support, ∀ i, m i ≤ k := fun m q i => (monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans h)
  refine ⟨∑ m ∈ y.support, y.coeff m • ((∏ i, X i ^ m (some i)) * b ^ (k - m none)), totalDegree_finsetSum_le fun m q => (totalDegree_smul_le _ _).trans
    ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ k fun i _ => by
      simpa using l m q _).trans (Nat.mul_le_mul_right k n))) ((totalDegree_pow _ _).trans (mul_comm R k ▸ Nat.mul_le_mul (Nat.sub_le _ _) d)))), ?_⟩
  rw [aeval_def _ y, eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [map_smul, map_mul, map_prod, map_pow, aeval_X, Fintype.prod_option, Option.elim, pow_sub₀ _ z (l m q none), inv_pow]
  rw [Algebra.smul_def]; ring
theorem w317588 (n : Fintype.card σ ≤ R) {f : κ → MvPolynomial σ ℚ} {b : MvPolynomial σ ℚ} (z : b ≠ 0) (h : ∀ i, (f i).totalDegree ≤ R)
    (h' : b.totalDegree ≤ R) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0)
    (H : ∀ M : Matrix Unit (Option κ) (MvPolynomial (Option σ) ℚ), (∀ i j, (M i j).totalDegree ≤ R + 1) → ∀ x, M *ᵥ x = 1 →
      ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ k) :
    ∃ c : κ → MvPolynomial σ ℚ, (∀ i, (c i).totalDegree ≤ R * k + R * k) ∧ b ^ k = ∑ i, c i * f i := by
  obtain ⟨e, w⟩ := (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (.span (.range f))).le (show b ∈ _ from fun x m =>
    v x fun i => m _ (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨c, w⟩ := Ideal.mem_span_range_iff_exists_fun.1 w
  obtain ⟨g, u⟩ := one_sub_dvd_one_sub_pow (X none * rename some b) e
  let M : Matrix Unit (Option κ) _ := of fun _ i => i.elim (1 - X none * rename some b) fun i => rename some (f i)
  have s : M *ᵥ (fun i => i.elim g fun i => X none ^ e * rename some (c i)) = 1 := funext fun _ => by
    have := congrArg (X none ^ e * rename some ·) w
    simp [M, mulVec, dotProduct, ← u, mul_pow, Finset.mul_sum] at this ⊢
    rw [← this, sub_add, sub_eq_self, sub_eq_zero]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, w223984, y2⟩ := H M (by
    rintro _ (_ | i)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ((add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le _ _).trans h')).trans_eq (add_comm _ _))))
    · exact (totalDegree_rename_le _ _).trans ((h i).trans R.le_succ)) _ s
  let x (i : σ) := algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X i)
  have w596062 : Function.Injective (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] _) := by
    rw [show ⇑(aeval x : MvPolynomial σ ℚ →ₐ[ℚ] _) = algebraMap _ _ from congrArg DFunLike.coe (ringHom_ext' (RingHom.ext_rat _ _) fun i => aeval_X x i :
      (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] _).toRingHom = algebraMap _ _)]
    exact IsFractionRing.injective _ _
  clear_value x
  have x0 := (map_ne_zero_iff _ w596062).2 z
  choose c c1 c2 using fun i => w114856 x x0 n h' (y2 (some i))
  refine ⟨c, c1, w596062 ?_⟩
  have := congrArg (aeval fun o : Option σ => o.elim (aeval x b)⁻¹ x) (congrFun (w223984.trans s) ())
  simp only [M, mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim_none, Option.elim_some, map_add, map_sum, map_mul, map_sub, map_one,
    aeval_X, aeval_rename, Function.comp_def, inv_mul_cancel₀ x0, sub_self, zero_mul, zero_add, Pi.one_apply] at this
  rw [map_pow, map_sum, ← mul_one (_ ^ k), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, c2]; ring
theorem w075181 (s : κ → Finset (σ →₀ ℕ)) (f : κ → MvPolynomial σ ℚ) (b : MvPolynomial σ ℚ) (x : Option (Σ i, s i) → ℚ) :
    ∑ t, x t • t.elim b (fun t => monomial t.2.1 1 * f t.1) = x none • b + ∑ i, (∑ m : s i, monomial m.1 (x (some ⟨i, m⟩))) * f i := by
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Fintype.sum_sigma, ← smul_mul_assoc, Finset.sum_mul, smul_monomial, smul_eq_mul,
    mul_one]
theorem w064912 {s : Finset (σ →₀ ℕ)} {y : s → ℤ} (h : ∀ m, |y m| ≤ k) (m) : |(∑ a : s, monomial a.1 (y a)).coeff m| ≤ k := by
  rw [coeff_sum]
  by_cases u : m ∈ s
  · rw [Finset.sum_eq_single ⟨m, u⟩ (fun m' _ e => by rw [coeff_monomial, if_neg fun r => e (Subtype.ext r)]) (by simp)]; simpa using h _
  · rw [Finset.sum_eq_zero fun m' _ => by rw [coeff_monomial, if_neg fun r : m'.1 = m => u (r ▸ m'.2)]]; simp
def w285140 (P : MvPolynomial σ ℤ) : MvPolynomial (σ ⊕ σ) ℤ := ∑ i, rename .inl (pderiv i P) * X (.inr i)
theorem v113546 {L : Type} [CommRing L] (x : σ → L) (δ : MvPolynomial σ ℤ →+ L) (h : ∀ a b, δ (a * b) = aeval x a * δ b + aeval x b * δ a) (P) :
    aeval (Sum.elim x fun i => δ (X i)) (w285140 P) = δ P := by
  simp only [w285140, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
  induction P using MvPolynomial.induction_on with
  | C a => rw [show δ (C a) = a • δ 1 by rw [← map_zsmul]; simp, show δ 1 = 0 by simpa using h 1 1]; simp [-eq_intCast]
  | add p q i j => simp [← i, ← j, add_mul, Finset.sum_add_distrib]
  | mul_X p i r => simp [h, ← r, pderiv_X, Pi.single_apply, apply_ite (aeval x), add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem w107538 {A S : Type} [CommRing A] [CommRing S] [Algebra A S] [Algebra.FiniteType A S] (h : ¬ Algebra.FormallyUnramified A S) :
    ∃ (L : Type) (_ : Field L) (y : S →+* L) (d : S →+ L), (∀ a b, d (a * b) = y a * d b + y b * d a) ∧ (∀ p, d (algebraMap A S p) = 0) ∧ ∃ a, d a ≠ 0 := by
  haveI := not_subsingleton_iff_nontrivial.1 fun c : Subsingleton (KaehlerDifferential A S) => h ⟨c⟩
  obtain ⟨W, u, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule S (KaehlerDifferential A S))).resolve_left bot_ne_top
  obtain ⟨I, _, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 u)
  let d := (f.toLinearMap ∘ₗ W.mkQ).compDer (KaehlerDifferential.D A S)
  refine ⟨_, Ideal.Quotient.field I, Ideal.Quotient.mk I, d.toLinearMap.toAddMonoidHom, d.leibniz, d.map_algebraMap, not_forall.1 fun c =>
    u.1 (top_unique ((KaehlerDifferential.span_range_derivation A S).ge.trans (Submodule.span_le.2 ?_)))⟩
  rintro _ ⟨a, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (f.map_eq_zero_iff.1 (c a))

variable {B : Type} [CommRing B] {ρ : σ → B}
theorem v749107 {L : Type} [CommRing L] (s : Subring.closure (Set.range ρ) = ⊤) : Function.Surjective (aeval ρ : MvPolynomial σ ℤ →ₐ[ℤ] B) ∧
    ∀ ξ : σ → L, (∀ P : MvPolynomial σ ℤ, aeval ρ P = 0 → aeval ξ P = 0) → ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P :=
  have u : Function.Surjective (aeval ρ : MvPolynomial σ ℤ →ₐ[ℤ] B).toRingHom := RingHom.range_eq_top.1 (top_unique (s.ge.trans
    (Subring.closure_le.2 fun _ ⟨i, e⟩ => ⟨X i, (aeval_X _ i).trans e⟩)))
  ⟨u, fun ξ h => ⟨RingHom.liftOfSurjective _ u ⟨(aeval ξ).toRingHom, h⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩⟩
theorem w691979 {L : Type} [CommRing L] (x : B →+* L) (P : MvPolynomial σ ℤ) : aeval (x ∘ ρ) P = x (aeval ρ P) :=
  (DFunLike.congr_fun (comp_aeval ρ x.toIntAlgHom) P).symm
variable [IsDomain B] [CharZero B] (s : Subring.closure (Set.range ρ) = ⊤)
include s
theorem w345994 {P : MvPolynomial σ ℤ} (h : ∀ x : B →+* ℂ, x (aeval ρ P) = 0) : aeval ρ P = 0 := by
  obtain ⟨L, _, _, j, i⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (j : B →+* L), Function.Injective j :=
    ⟨_, _, inferInstance, _, IsFractionRing.injective B (FractionRing B)⟩
  have e : ∀ P, map (algebraMap ℤ ℚ) P ∈ RingHom.ker (aeval (R := ℚ) (j ∘ ρ)) ↔ aeval ρ P = 0 := fun P => by
    rw [RingHom.mem_ker, aeval_map_algebraMap, w691979, map_eq_zero_iff _ i]
  refine (e P).1 ((RingHom.ker_isPrime _).radical.le ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le fun ξ m => ?_))
  obtain ⟨x, q⟩ := (v749107 s).2 ξ fun Q z => (aeval_map_algebraMap ℚ ξ Q).symm.trans (m _ ((e Q).2 z))
  rw [aeval_map_algebraMap, ← q, h]
theorem w033404 {E : IntermediateField ℚ ℂ} [NumberField E] (β : Module.Basis κ ℚ E) {g : MvPolynomial σ ℂ} (m : ∀ a, g.coeff a ∈ E)
    (v : ∀ x : B →+* ℂ, eval (x ∘ ρ) g = 0) {c : ℂ} (c0 : c ≠ 0) {P : κ → MvPolynomial σ ℤ}
    (h : ∀ i a, ((P i).coeff a : ℂ) = c * Algebra.trace ℚ E (⟨_, m a⟩ * β i)) :
    (∀ i, aeval ρ (P i) = 0) ∧ g = ∑ i, (c⁻¹ * β.traceDual i) • map (algebraMap ℤ ℂ) (P i) := by
  choose τ t using fun ι : E →ₐ[ℚ] ℂ => w810138.w557246.w329596 w810138.F.w094303 E.toSubfield (w810138.w557246.w089290 _ fun _ => w810138.w557246.w351632 E) ι.toRingHom
  refine ⟨fun i => w345994 s fun x => ?_, MvPolynomial.ext _ _ fun a => (congrArg E.val (β.traceDual.sum_repr ⟨_, m a⟩)).symm.trans ?_⟩
  · rw [← w691979, ← aeval_map_algebraMap ℂ, show map (algebraMap ℤ ℂ) (P i) = ∑ ι : E →ₐ[ℚ] ℂ, (c * ι (β i)) • map (τ ι).toRingHom g from
      MvPolynomial.ext _ _ fun a => by
        rw [coeff_map, eq_intCast, h, show ∀ x : E, (Algebra.trace ℚ E x : ℂ) = ∑ ι : E →ₐ[ℚ] ℂ, ι x from fun x => trace_eq_sum_embeddings (K := ℚ) ℂ (x := x),
          coeff_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ι _ => by
          rw [coeff_smul, coeff_map, map_mul, show (τ ι).toRingHom (g.coeff a) = ι ⟨_, m a⟩ from t ι ⟨_, m a⟩, smul_eq_mul]; ring, map_sum]
    refine Finset.sum_eq_zero fun ι _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ?_)
    have := (map_eval (τ ι).toRingHom _ g).symm.trans ((congrArg _ (v ((τ ι).symm.toRingHom.comp x))).trans (map_zero _))
    simpa [Function.comp_def] using this
  rw [coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_smul, coeff_map, eq_intCast, h, Module.Basis.traceDual_repr_apply, Rat.smul_def, Algebra.traceForm_apply]
  simp; field_simp
omit s
variable {n N : ℕ} {T : Fin n → MvPolynomial σ ℤ} (z : 0 < N)
  (e : (eval₂Hom (Int.castRingHom _) (algebraMap B (Localization.Away (N : B)) ∘ fun b => aeval ρ (T b))).Etale)
include z e
theorem v833398 {G : Set (MvPolynomial σ ℤ)} (g : ∀ ξ : σ → DualNumber ℂ, (∀ P ∈ G, aeval ξ P = 0) → ∃ x : B →+* _, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P)
    (w : σ ⊕ σ → ℂ) (h : ∀ P ∈ G, aeval w (rename .inl P) = 0 ∧ aeval w (w285140 P) = 0) (h' : ∀ b, aeval w (w285140 (T b)) = 0) (i) : w (.inr i) = 0 := by
  let ξ (i : σ) : DualNumber ℂ := ⟨w (.inl i), w (.inr i)⟩
  let π := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
  have a : ∀ P : MvPolynomial σ ℤ, (aeval ξ P).fst = aeval (w ∘ .inl) P := fun P => (w691979 π P).symm
  have b : ∀ P : MvPolynomial σ ℤ, aeval w (w285140 P) = (aeval ξ P).snd := fun P => by
    refine .trans (congrArg (aeval · (w285140 P)) (funext ?_)) (v113546 (w ∘ .inl) ((TrivSqZeroExt.sndHom ℂ ℂ).toAddMonoidHom.comp
      (aeval ξ).toRingHom.toAddMonoidHom) (fun p q => (congrArg TrivSqZeroExt.snd (map_mul (aeval ξ) p q)).trans ((DualNumber.snd_mul _ _).trans
        (by rw [a, a, mul_comm _ (aeval _ q)]; rfl))) P)
    rintro (j | j)
    exacts [rfl, (congrArg TrivSqZeroExt.snd (aeval_X (R := ℤ) ξ j)).symm]
  obtain ⟨x, q⟩ := g ξ fun P m => TrivSqZeroExt.ext ((a P).trans ((aeval_rename _ _ _).symm.trans (h P m).1)) ((b P).symm.trans (h P m).2)
  obtain ⟨y, r⟩ : ∃ y : Localization.Away (N : B) →+* DualNumber ℂ, ∀ a, y (algebraMap B _ a) = x a := ⟨_, IsLocalization.Away.lift_eq (N : B)
    (by simpa using (Nat.cast_ne_zero.2 z.ne').isUnit.map (algebraMap ℂ (DualNumber ℂ)))⟩
  generalize hφ : eval₂Hom (Int.castRingHom _) (algebraMap B (Localization.Away (N : B)) ∘ fun b => aeval ρ (T b)) = φ at e
  letI := φ.toAlgebra
  letI := (y.comp φ).toAlgebra
  haveI := e.toAlgebra
  have := DFunLike.congr_fun (Algebra.FormallyUnramified.ext' (R := MvPolynomial (Fin n) ℤ) π ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun p u q v => TrivSqZeroExt.ext (by simp [show p.fst = 0 from u]) (by simp [show p.fst = 0 from u, show q.fst = 0 from v])⟩
    ⟨y, fun _ => rfl⟩ ⟨((TrivSqZeroExt.inlHom ℂ ℂ).comp π).comp y, RingHom.congr_fun (f := (((TrivSqZeroExt.inlHom ℂ ℂ).comp π).comp y).comp φ)
      (g := y.comp φ) (ringHom_ext' (RingHom.ext_int _ _) fun c => TrivSqZeroExt.ext rfl (by
        simp only [← hφ, RingHom.comp_apply, eval₂Hom_X', Function.comp_apply, r, q, ← b, h']; rfl))⟩ fun _ => rfl) (algebraMap B _ (aeval ρ (X i : MvPolynomial σ ℤ)))
  have := congrArg TrivSqZeroExt.snd (((r _).trans (q _)).symm.trans this)
  rwa [aeval_X] at this
include s
theorem v066965 {M : ℕ} (z' : 0 < M) (h : ∀ (L : Type) [Field L] (w : σ ⊕ σ → L), (M : L) ≠ 0 →
    (∀ P : MvPolynomial σ ℤ, aeval ρ P = 0 → aeval w (rename .inl P) = 0 ∧ aeval w (w285140 P) = 0) → (∀ b, aeval w (w285140 (T b)) = 0) → ∀ i, w (.inr i) = 0) :
    (eval₂Hom (Int.castRingHom _) (algebraMap B (Localization.Away (M : B)) ∘ fun b => aeval ρ (T b))).Etale := by
  have l : ∀ {M : ℕ}, 0 < M → Submonoid.powers (M : B) ≤ nonZeroDivisors B := fun z =>
    powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.2 z.ne')
  have c : ∀ M : B, eval₂Hom (Int.castRingHom _) (algebraMap B (Localization.Away M) ∘ fun b => aeval ρ (T b)) =
      (algebraMap B _).comp (eval₂Hom (Int.castRingHom _) fun b => aeval ρ (T b)) := fun M => ringHom_ext' (RingHom.ext_int _ _) (by simp)
  rw [c] at e ⊢
  generalize hφ : (eval₂Hom (Int.castRingHom _) fun b => aeval ρ (T b)) = φ at e
  algebraize [φ]
  haveI := IsLocalization.isDomain_localization (l z)
  haveI := IsLocalization.isDomain_localization (l z')
  haveI : Algebra.Etale (MvPolynomial (Fin n) ℤ) (Localization.Away (N : B)) := RingHom.etale_algebraMap.1 e
  haveI : FaithfulSMul (MvPolynomial (Fin n) ℤ) (Localization.Away (M : B)) := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective _ (l z')).comp (.of_comp (f := algebraMap B (Localization.Away (N : B)))
      (FaithfulSMul.algebraMap_injective (MvPolynomial (Fin n) ℤ) (Localization.Away (N : B)))))
  haveI : Algebra.FiniteType ℤ B := .of_surjective _ (v749107 (L := ℤ) s).1
  haveI : Algebra.FiniteType (MvPolynomial (Fin n) ℤ) B := .of_restrictScalars_finiteType ℤ _ _
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) ℤ) B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) ℤ) (Localization.Away (M : B)) := inferInstance
  suffices Algebra.FormallyUnramified (MvPolynomial (Fin n) ℤ) (Localization.Away (M : B)) from RingHom.etale_algebraMap.2 w581521.w934757.w839382
  by_contra u
  obtain ⟨L, _, y, d, d1, d2, a, d3⟩ := w107538 u
  let x := y.comp (algebraMap B _)
  have m0 : (M : L) ≠ 0 := map_natCast x M ▸ ((IsLocalization.Away.algebraMap_isUnit (M : B)).map y).ne_zero
  have r : ∀ P : MvPolynomial σ ℤ, aeval (Sum.elim (x ∘ ρ) fun i => d (algebraMap B _ (aeval ρ (X i : MvPolynomial σ ℤ)))) (w285140 P) =
      d (algebraMap B _ (aeval ρ P)) := v113546 (x ∘ ρ) (d.comp ((algebraMap B _).comp (aeval ρ).toRingHom).toAddMonoidHom)
    fun a b => by rw [w691979, w691979]; exact (congrArg d (map_mul ((algebraMap B _).comp (aeval ρ).toRingHom) a b)).trans (d1 _ _)
  have v := h _ _ m0 (fun P o => ⟨by rw [aeval_rename, Sum.elim_comp_inl, w691979, o, map_zero], by rw [r, o, map_zero, map_zero]⟩) fun b =>
    (r _).trans ((congrArg (fun a => d (algebraMap B _ a)) (show _ = φ (X b) by simp [← hφ])).trans (d2 (X b)))
  apply d3
  obtain ⟨j, b, o⟩ := IsLocalization.Away.surj (M : B) a
  obtain ⟨P, rfl⟩ := (v749107 (L := ℤ) s).1 b
  have := r P
  rw [← o, map_natCast, ← Nat.cast_pow, mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow, w285140, map_sum,
    Finset.sum_eq_zero fun i _ => by rw [map_mul, aeval_X, v i, mul_zero]] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero j m0)

end w399838.w788649
