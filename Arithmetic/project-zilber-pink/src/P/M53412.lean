import P.M83538

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w726954
open MvPolynomial Ideal.Quotient
open Algebra hiding mk

theorem w277219 {A A' S : Type} [CommRing A] [CommRing A'] [CommRing S] (q : A →+* A') (hq : Function.Surjective q)
    (f : A' →+* S) (hf : f.Etale) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (c : T →+* S), Algebra.Etale A T ∧
      Function.Surjective c ∧ c.comp (algebraMap A T) = f.comp q ∧ RingHom.ker c ≤ (RingHom.ker q).map (algebraMap A T) := by
  classical
  letI := f.toAlgebra
  obtain ⟨ι, σ, _, _, P, hP⟩ := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 hf).out
  cases nonempty_fintype σ
  choose F hF using fun j => map_surjective q hq (P.relation j)
  let c₀ : MvPolynomial ι A →+* S := (aeval P.val : MvPolynomial ι A' →ₐ[A'] S).toRingHom.comp (map q)
  let P₀ := PreSubmersivePresentation.naive (v := F) P.map P.map_inj
  let c₁ := Ideal.Quotient.lift (Ideal.span (Set.range F)) c₀ fun a h => Ideal.span_le (I := RingHom.ker c₀).2
    (Set.range_subset_iff.2 fun j => (congrArg (aeval P.val) (hF j)).trans (P.aeval_val_relation j)) h
  have u : IsUnit (c₁ P₀.jacobian) := by
    have := P.jacobian_isUnit
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Generators.algebraMap_apply] at this ⊢
    convert this
    have e : ∀ s : MvPolynomial ι A, aeval P₀.val s = mk _ s := DFunLike.congr_fun
      (algHom_ext (g := Ideal.Quotient.mkₐ A _) fun i => aeval_X _ i)
    refine (congrArg c₁ (e P₀.jacobiMatrix.det)).trans (congrArg (aeval P.val) (((map q).map_det P₀.jacobiMatrix).trans
      (congrArg Matrix.det (Matrix.ext fun i j => ?_))))
    rw [PreSubmersivePresentation.jacobiMatrix_apply, ← hF, pderiv_map]
    exact congrArg (map q) (P₀.jacobiMatrix_apply i j)
  let T := Localization.Away P₀.jacobian
  have e : ∀ s, IsLocalization.Away.lift P₀.jacobian u (algebraMap _ T (mk _ s)) = c₀ s := fun s => IsLocalization.Away.lift_eq _ u _
  have ta : ∀ a, algebraMap A T a = algebraMap _ T (mk (Ideal.span (Set.range F)) (C a)) := IsScalarTower.algebraMap_apply A _ T
  refine ⟨T, inferInstance, inferInstance, IsLocalization.Away.lift P₀.jacobian u,
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.2 (SubmersivePresentation.isStandardSmoothOfRelativeDimension
      ⟨(PreSubmersivePresentation.localizationAway T P₀.jacobian).comp P₀, ?_⟩ ?_), fun s => ?_,
    RingHom.ext fun a => ((congrArg _ (ta a)).trans (e (C a))).trans ((congrArg (aeval P.val) (map_C q a)).trans (aeval_C _ _)), fun z hz => ?_⟩
  · rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
      PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
  · simp only [Presentation.dimension, Nat.card_sum] at hP ⊢
    omega
  · obtain ⟨s, rfl⟩ := P.aeval_val_surjective s
    obtain ⟨s, rfl⟩ := map_surjective q hq s
    exact ⟨_, e s⟩
  obtain ⟨⟨s, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers P₀.jacobian) z
  obtain ⟨s, rfl⟩ := mk_surjective s
  have : s ∈ (Ideal.map (map q) (Ideal.span (Set.range F))).comap (map q) := by
    rw [Ideal.map_span, ← Set.range_comp, show map q ∘ F = P.relation from funext hF, P.span_range_relation_eq_ker,
      P.ker_eq_ker_aeval_val]
    exact (e s).symm.trans (by rw [← h, map_mul, hz, zero_mul])
  rw [Ideal.comap_map_of_surjective _ (map_surjective q hq), ← RingHom.ker_eq_comap_bot, MvPolynomial.ker_map] at this
  rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units T m), h]
  have l : Ideal.span (Set.range F) ⊔ Ideal.map C (RingHom.ker q) ≤ ((RingHom.ker q).map (algebraMap A T)).comap
      ((algebraMap _ T).comp (mk (Ideal.span (Set.range F)))) := sup_le (fun a h => Ideal.mem_comap.2 (by
    rw [RingHom.comp_apply, eq_zero_iff_mem.2 h, map_zero]; exact zero_mem _)) (Ideal.map_le_iff_le_comap.2 fun a h =>
      Ideal.mem_comap.2 (Ideal.mem_comap.2 (by rw [RingHom.comp_apply, ← ta]; exact Ideal.mem_map_of_mem _ h)))
  exact l this

theorem v236714 {T S C : Type} [CommRing T] [CommRing S] [CommRing C] (f : T →+* S) (hf : Function.Surjective f) (g : T →+* C)
    (h : ∀ z, f z = 0 → g z = 0) : ∃ k : S →+* C, ∀ z, k (f z) = g z := ⟨_, f.liftOfSurjective_comp_apply hf ⟨g, h⟩⟩

theorem v537254 {A T R B : Type} [CommRing A] [CommRing T] [CommRing R] [CommRing B] [Algebra A T] [Algebra A B] [Algebra.Etale A T]
    {p : ℕ} (reg : IsRegular (p : R)) (φ : T →+* R) (s : ∀ r, ∃ z w, r = φ z + p * w) (i : ∀ z, (p : R) ∣ φ z → (p : T) ∣ z)
    (I : Ideal B) [IsAdicComplete I B] (hp : (p : B) ∈ I) (x : R →+* B ⧸ I)
    (h : ∀ a, x (φ (algebraMap A T a)) = mk I (algebraMap A B a)) :
    ∃! x' : R →+* B, (mk I).comp x' = x ∧ ∀ a, x' (φ (algebraMap A T a)) = algebraMap A B a := by
  have s' : ∀ n r, ∃ z w, r = φ z + p ^ n * w := fun n r => by
    induction n with
    | zero => exact ⟨0, r, by simp⟩
    | succ n ih =>
      obtain ⟨z, w, rfl⟩ := ih
      obtain ⟨z', w, rfl⟩ := s w
      exact ⟨z + p ^ n * z', w, by simp only [map_add, map_mul, map_pow, map_natCast]; ring⟩
  have i' : ∀ n z, (p : R) ^ n ∣ φ z → (p : T) ^ n ∣ z := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro z ⟨w, e⟩
      obtain ⟨z, rfl⟩ := i z ⟨p ^ n * w, by rw [e]; ring⟩
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact pow_succ' (p : T) n ▸ mul_dvd_mul_left _ (ih z ⟨w, reg.1 e⟩)
  have ex : ∀ n (J : Ideal B), I ^ n ≤ J → ∀ g g' : R →+* B ⧸ J, (∀ z, g (φ z) = g' (φ z)) → g = g' := fun n J l g g' e =>
    RingHom.ext fun r => by
      obtain ⟨z, w, rfl⟩ := s' n r
      have : (p : B ⧸ J) ^ n = 0 := by
        rw [← map_natCast (mk J), ← map_pow, eq_zero_iff_mem.2 (l (Ideal.pow_mem_pow hp n))]
      simp only [map_add, map_mul, map_pow, map_natCast, this, zero_mul, e]
  obtain ⟨ψ, hψ⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := A) (I := I) ⟨x.comp φ, h⟩
  have : ∀ n, ∃ g : R →+* B ⧸ I ^ n, ∀ z, g (φ z) = mk _ (ψ z) := fun n =>
    (v236714 ((mk (Ideal.span {(p : R) ^ n})).comp φ) (fun r => by
      obtain ⟨r, rfl⟩ := mk_surjective r
      obtain ⟨z, w, rfl⟩ := s' n r
      exact ⟨z, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨w, add_sub_cancel_left _ _⟩)).symm⟩)
      ((mk (I ^ n)).comp (ψ : T →+* B)) fun z m => eq_zero_iff_mem.2 (by
        obtain ⟨w, rfl⟩ := i' n z (Ideal.mem_span_singleton.1 (eq_zero_iff_mem.1 m))
        rw [map_mul, map_pow, map_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n))).elim fun k hk => ⟨k.comp (mk _), hk⟩
  choose g hg using this
  have c : ∀ {m n : ℕ} (l : m ≤ n), (factorPow I l).comp (g n) = g m := fun l => ex _ _ le_rfl _ _ fun z => by
    rw [RingHom.comp_apply, hg, hg]; rfl
  have hs : ⨅ n, I ^ n = ⊥ := by simpa using (inferInstance : IsHausdorff I B).iInf_pow_smul
  have e : ∀ z, IsAdicComplete.liftRingHom I g c (φ z) = ψ z := fun z => sub_eq_zero.1 (Ideal.mem_bot.1 (hs ▸ Ideal.mem_iInf.2
    fun n => Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftRingHom I g c n _).trans (hg n z))))
  refine ⟨_, ⟨ex 1 I (pow_one I).le _ _ fun z => (congrArg (mk I) (e z)).trans (DFunLike.congr_fun hψ z),
    fun a => (e _).trans (ψ.commutes a)⟩, fun y ⟨w223984, y2⟩ => IsAdicComplete.eq_liftRingHom I g c y fun n =>
      ex n _ le_rfl _ _ fun z => (congrArg (mk _) (DFunLike.congr_fun (FormallyUnramified.ext_of_iInf (g₁ := ⟨y.comp φ, y2⟩)
        (g₂ := ψ) I hs fun z => (DFunLike.congr_fun w223984 _).trans (DFunLike.congr_fun hψ z).symm) z)).trans (hg n z).symm⟩

theorem w895915 : w557007 := by
  rintro p m R _ t ⟨reg, _⟩ ⟨f, hf, ht⟩ B _ I _ hp x τ hτ
  obtain ⟨T, _, _, c, _, c1, c2, w915672⟩ := w277219 (map (Int.castRingHom (ZMod p))) (map_surjective _ (ZMod.ringHom_surjective _)) f hf
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast] at w915672
  letI := (eval₂Hom (Int.castRingHom R) t).toAlgebra
  letI := (eval₂Hom (Int.castRingHom B) τ).toAlgebra
  have w778853 : ∀ i, algebraMap (MvPolynomial (Fin m) ℤ) R (X i) = t i := eval₂Hom_X' _ _
  have w468464 : ∀ i, algebraMap (MvPolynomial (Fin m) ℤ) B (X i) = τ i := eval₂Hom_X' _ _
  have ext : ∀ {C : Type} [CommRing C] (g g' : MvPolynomial (Fin m) ℤ →+* C), (∀ i, g (X i) = g' (X i)) → ∀ a, g a = g' a :=
    fun g g' h => DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) h)
  obtain ⟨φ, hφ⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := MvPolynomial (Fin m) ℤ) (I := Ideal.span {(p : R)})
    ⟨c, ext (c.comp (algebraMap _ T)) (algebraMap _ _) fun i => by
      rw [c2, RingHom.comp_apply, map_X, ht, ← w778853]; rfl⟩
  replace hφ : ∀ z, mk _ (φ z) = c z := DFunLike.congr_fun hφ
  have Y : ∀ i, φ (algebraMap _ T (X i : MvPolynomial (Fin m) ℤ)) = t i := fun i => (φ.commutes _).trans (w778853 i)
  obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := v537254 (A := MvPolynomial (Fin m) ℤ) reg (φ : T →+* R) (fun r => by
      obtain ⟨z, e⟩ := c1 (mk _ r)
      obtain ⟨w, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((hφ z).trans e).symm)
      exact ⟨z, w, eq_add_of_sub_eq' e⟩) (fun z d => Ideal.mem_span_singleton.1 (w915672
      ((hφ z).symm.trans (eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d))))) I hp x
      (ext (x.comp ((φ : T →+* R).comp (algebraMap _ T))) ((mk I).comp (algebraMap _ B)) fun i => (congrArg x (Y i)).trans
        ((hτ i).symm.trans (congrArg (mk I) (w468464 i).symm)))
  exact ⟨y, ⟨w223984, fun i => by rw [← Y, ← w468464]; exact y2 _⟩, fun z ⟨w617143, w020316⟩ => w501625 z ⟨w617143, ext (z.comp ((φ : T →+* R).comp
    (algebraMap _ T))) (algebraMap _ B) fun i => (congrArg z (Y i)).trans ((w020316 i).trans (w468464 i).symm)⟩⟩

end w581521.w380013.w726954
