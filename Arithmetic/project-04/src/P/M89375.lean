import P.M92743
import P.M46241
import P.M55937
import P.M43362

noncomputable section

namespace w439130.w680124

open MvPolynomial NumberField Module V.w052580 V.w618655 v518328 w772194 w494928

namespace w719066

variable {M : ℕ} (b : Fin (M + 1))

def w238639 : Option (Fin (M + 1)) → Fin (M + 2) :=
  fun o => o.elim (Fin.last (M + 1)) fun i => (Equiv.swap 0 b i).castSucc

def lift {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : Fin (M + 2) → R :=
  Fin.snoc (α := fun _ => R) (fun j => y (Equiv.swap 0 b j) / y b) θ

variable {b}

theorem w451096 {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : lift b y θ (Fin.last (M + 1)) = θ := by
  simp [lift]

theorem w403817 {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) :
    lift b y θ ∘ w238639 b = fun o => o.elim θ ((y b)⁻¹ • y) := by
  funext o
  cases o <;> simp [lift, w238639, div_eq_inv_mul]

theorem v038501 {R : Type} [Field R] {y : Fin (M + 1) → R} (θ : R) (hb : y b ≠ 0) : lift b y θ 0 = 1 := by
  change lift b y θ (Fin.castSucc 0) = 1
  simp [lift, hb]

theorem w742661 {F : Type} [Field F] [NumberField F] {y : Fin (M + 1) → F} (θ : F)
    (hb : y b ≠ 0) : Height.logHeight y ≤ Height.logHeight (lift b y θ) := by
  rw [← Height.logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have : (y b)⁻¹ • y = lift b y θ ∘ fun i => (Equiv.swap 0 b i).castSucc :=
    funext fun i => by simp [lift, div_eq_inv_mul]
  rw [this]
  exact Height.logHeight_comp_le _ _

theorem w306758 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval f P) = aeval (fun i => φ (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end w719066

theorem w453811 {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ (P : MvPolynomial σ ℤ) (c : ℤ), c ≠ 0 ∧ map (algebraMap ℤ ℚ) P = Q * C (algebraMap ℤ ℚ c) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := ℤ) (S := ℚ)
  obtain ⟨⟨P, s⟩, hP⟩ := IsLocalization.surj (Submonoid.map (C (σ := σ)) (nonZeroDivisors ℤ)) Q
  obtain ⟨c, hc, hcs⟩ := Submonoid.mem_map.mp s.2
  refine ⟨P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [MvPolynomial.algebraMap_def] at hP
  rw [← hP, ← hcs, map_C]

theorem w402160 {M : ℕ} {α : ℂ} (hα : IsIntegral ℚ α)
    (f : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α})) :
    ∃ Q : MvPolynomial (Option (Fin (M + 1))) ℚ,
      aeval (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X) Q = f := by
  let Φ : MvPolynomial (Option (Fin (M + 1))) ℚ →ₐ[ℚ] MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α}) :=
    aeval fun o => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X
  suffices f ∈ Φ.range from (AlgHom.mem_range Φ).mp this
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, -, hp⟩ := (IntermediateField.adjoin.powerBasis hα).exists_eq_aeval c
    rw [IntermediateField.adjoin.powerBasis_gen] at hp
    refine ⟨Polynomial.aeval (X none) p, ?_⟩
    have hX : Φ (X none) = algebraMap _ _ (IntermediateField.AdjoinSimple.gen ℚ α) := by simp [Φ, algebraMap_eq]
    show Φ (Polynomial.aeval (X none) p) = C c
    rw [← Polynomial.aeval_algHom_apply Φ, hX, Polynomial.aeval_algebraMap_apply, algebraMap_eq, hp]
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp ⟨X (some i), by simp [Φ]⟩

open w719066 in
theorem w750075 (w080602 : w824234.w037448) {G : ℕ → ℕ} (w755951 : w659887 G) {g M : ℕ}
    {E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)} (hMg : M ≤ g) (hE : ∀ P ∈ E, ∃ a, w232148 g a P)
    {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {θ : F} (hθ : w536890 g ![θ])
    {y : Fin (M + 1) → F} (hy : y ∈ w097496 θ E) :
    Height.logHeight y ≤ G (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (η : Fin (M + 1) → ℂ) (b : Fin (M + 1)),
        σ θ ∈ k ∧ η b = 1 ∧ η ∈ w097496 (σ θ) E ∧
        (∀ a (f : MvPolynomial (Fin (M + 1)) k), f.IsHomogeneous a → aeval η f = 0 → aeval (σ ∘ y) f = 0) ∧
        ¬ w824234.w206673 (IntermediateField.adjoin k (Set.range η)) := by
  obtain ⟨hy0, w716559⟩ := hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
  rcases w755951 (g + 1) (M + 1) (by omega) F (lift b y θ) (v038501 θ hb) with hle | ⟨V, -, -, w217862, w005232, hgen⟩
  · left
    refine ((w742661 θ hb).trans hle).trans_eq ?_
    rw [Nat.add_right_comm]
  right
  have w836756 : ∀ P ∈ E, aeval V.x (rename (w238639 b) P) = 0 := by
    intro P hP
    obtain ⟨a, ha⟩ := hE P hP
    refine w005232 _ (w586498 (Nat.le_succ g) (w903527 ha.2 _)) ?_
    rw [aeval_rename, w403817]
    change v080867 θ ((y b)⁻¹ • y) P = 0
    rw [w541129 ha.1, w716559 P hP, mul_zero]
  obtain ⟨H, w152520, w954584, w247058⟩ := hθ
  have w757326 : aeval (fun _ : Fin 1 => V.x (Fin.last (M + 1))) H = 0 := by
    have h1 := w005232 (rename (fun _ => Fin.last (M + 1)) H) (w586498 (Nat.le_succ g) (w903527 w954584 _)) (by
      rw [aeval_rename]
      refine (congrArg (fun f => aeval f H) (funext fun i => ?_)).trans w247058
      fin_cases i
      simp [w451096])
    rwa [aeval_rename] at h1
  have w981017 : IsAlgebraic ℤ (V.x (Fin.last (M + 1))) := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Fin 1 => V.x (Fin.last (M + 1)) :=
      algebraicIndependent_unique_type_iff.mpr h
    exact w152520 (algebraicIndependent_iff_injective_aeval.mp hind (w757326.trans (map_zero _).symm))
  have w214345 : IsIntegral ℚ (V.x (Fin.last (M + 1))) :=
    isAlgebraic_iff_isIntegral.mp (w981017.extendScalars (algebraMap ℤ ℚ).injective_int)
  obtain ⟨c, hc, w173639⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1))))
  have hqt := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1)))) (minpoly.aeval ℚ (V.x (Fin.last (M + 1))))
  have w098646 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (minpoly ℚ (V.x (Fin.last (M + 1))))) = 0 := by
    have h1 := w217862 (Polynomial.aeval (X (Fin.last (M + 1)) : MvPolynomial (Fin (M + 2)) ℤ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1))))))
      (by rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hqt)
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, w451096] at h1
  have hw : Polynomial.aeval (σ θ) (minpoly ℚ (V.x (Fin.last (M + 1)))) = 0 := by
    have h2 := Polynomial.aeval_algHom_apply σ.toIntAlgHom θ
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1)))))
    rw [w098646, map_zero] at h2
    change Polynomial.aeval (σ θ) _ = 0 at h2
    rw [← Polynomial.aeval_map_algebraMap ℚ, w173639, map_zsmul] at h2
    exact (smul_eq_zero.mp h2).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  obtain ⟨φ, hφ⟩ := w498756 V.basis w214345 hw
  let η : Fin (M + 1) → ℂ := fun i => φ (V.x (w238639 b (some i)))
  have w370142 : η b = 1 := by simp [η, w238639, V.one]
  have w169502 : ∀ P, φ (aeval V.x (rename (w238639 b) P)) = v080867 (σ θ) η P := by
    intro P
    rw [aeval_rename, w306758, v080867]
    refine congrArg (fun f => aeval f P) (funext fun o => ?_)
    cases o
    · exact hφ
    · rfl
  have hint : IsIntegral ℚ (σ θ) := (Algebra.IsIntegral.isIntegral θ).map σ.toRatAlgHom
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {σ θ}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {σ θ}) := ⟨⟩
  refine ⟨IntermediateField.adjoin ℚ {σ θ}, inferInstance, η, b, IntermediateField.mem_adjoin_simple_self ℚ (σ θ),
    w370142, ⟨fun h0 => one_ne_zero (w370142.symm.trans (congrFun h0 b)), fun P hP => ?_⟩, ?_, ?_⟩
  · rw [← w169502, w836756 P hP, map_zero]
  ·
    intro a f hf w565943
    obtain ⟨Qq, hQq⟩ := w402160 hint f
    obtain ⟨Q, c, hc, hQ⟩ := w453811 Qq
    have w107972 : ∀ x : Fin (M + 1) → ℂ, v080867 (σ θ) x Q = aeval x f * c := by
      intro x
      rw [show v080867 (σ θ) x Q = v080867 (algebraMap _ ℂ (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) x Q from rfl,
        ← w423085 (IntermediateField.AdjoinSimple.gen ℚ (σ θ)) Q x, w851589,
        ← MvPolynomial.aeval_map_algebraMap ℚ
          (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) X) Q,
        hQ, map_mul, hQq, map_mul]
      simp
    have h1 : aeval V.x (rename (w238639 b) Q) = 0 := by
      rw [← map_eq_zero φ, w169502, w107972, w565943, zero_mul]
    have h2 := w217862 _ h1
    rw [aeval_rename, w403817] at h2
    have h3 := congrArg σ h2
    rw [w306758, map_zero] at h3
    have h4 : v080867 (σ θ) (σ (y b)⁻¹ • (σ ∘ y)) Q = 0 := by
      rw [v080867]
      refine (congrArg (fun f => aeval f Q) (funext fun o => ?_)).trans h3
      cases o <;> simp
    have e : σ (y b)⁻¹ • (⇑σ ∘ y) = fun i => σ (y b)⁻¹ ^ (1 : Fin (M + 1) → ℕ) i * (σ ∘ y) i :=
      funext fun i => by simp
    rw [w107972, e, w224380 hf] at h4
    rcases mul_eq_zero.mp h4 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ((map_ne_zero σ).mpr (inv_ne_zero hb)))
    · exact absurd h (Int.cast_ne_zero.mpr hc)
  · intro w319278
    have hrange : Set.range (fun j => φ (V.x j)) = insert (σ θ) (Set.range η) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => exact Or.inl hφ
        | cast i =>
          refine Or.inr ⟨Equiv.swap 0 b i, ?_⟩
          simp [η, w238639]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨_, hφ⟩
        · exact ⟨_, rfl⟩
    have hL : (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ =
        φ.toRatAlgHom.fieldRange := by
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, ← hrange,
        show Set.range (fun j => φ (V.x j)) = φ.toRatAlgHom '' Set.range V.x from Set.range_comp _ _,
        ← IntermediateField.adjoin_map, V.top]
      apply SetLike.coe_injective
      rw [IntermediateField.coe_map, AlgHom.coe_fieldRange]
      simp
    let e : V.K ≃+* (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ :=
      ((AlgHom.equivFieldRange φ.toRatAlgHom).trans (IntermediateField.equivOfEq hL.symm)).toRingEquiv
    exact hgen (w080602.2 _ _ e.symm w319278)

end w439130.w680124
