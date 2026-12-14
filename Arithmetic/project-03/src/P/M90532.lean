module
public import P.M54826
import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w653268 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (p : MvPolynomial (w935068 g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => w304546 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (w429382.w093723 hτ.2 c)

private theorem w101735 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) : (w798904 k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [w798904, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := w429382.w803608
      (w653268 s hτ p) (ex _ hp)
    have h2 := w429382.w803608
      (w653268 s hτ q) (ex _ hq)
    obtain ⟨z, w922698, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero w922698 hz2 (congrFun hpq z)

private theorem w439103 {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    w798904 k s τ M =
      Ideal.comap (MvPolynomial.map s) (w798904 ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [w798904, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem w945861 {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w856600 : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := w856600.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have w778764 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff w856600 w856600.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k w778764.isAlgebraic
    exact ⟨a, Subtype.ext ((w856600.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, w566469, w451865, w582104⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have w432456 : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      w566469, minpoly.aeval]
  have w795580 : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← w451865, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen w432456) w582104.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE w795580)
      (Fin.castLE_injective w795580)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' w856600.toLinearMap (LinearMap.ker_eq_bot.mpr w856600.injective)
  exact H.linearIndependent_left hxA

theorem w598973 : w573904 := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ w799057 halg
  classical
  have hI₁ := w439103 (M := M) i₁ τ
  have hI := w439103 (M := M) i τ
  have w253162 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (w935068 g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have w168209 : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (w798904 L₁ i₁ τ M) =
      w798904 L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, w253162]
  have : (w798904 L₁ i₁ τ M).IsPrime := w101735 i₁ hτ
  let Q₁ := MvPolynomial (w935068 g M) L₁ ⧸ w798904 L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (w935068 g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have w784983 : RingHom.ker ρ₁ = w798904 L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have w077858 : w211016 L₁ i₁ τ M := by
    unfold w211016
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← w799057, ← w253162, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr w168209.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (w935068 g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (w935068 g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have w225531 : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have w727592 : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ w798904 L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [w784983] at h
    rw [← w168209, Ideal.mem_comap, h]
    rfl
  have w891286 : ∀ p, ρ p = 0 ↔ p ∈ w798904 L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (w798904 L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M
  let w450716 : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (w891286 p).mpr hp
  let w023991 : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have w192077 : Function.Injective w450716 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((w891286 p).mp hx)
  have w216979 : Function.Injective w023991 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let w035694 := FractionRing Q
  let α : w035694 →ₐ[L] F := IsFractionRing.liftAlgHom w192077
  let β : w035694 →+* F₁ := IsFractionRing.lift w216979
  let π : MvPolynomial (w935068 g M) L →+* w035694 :=
    (algebraMap Q w035694).comp (Ideal.Quotient.mk _)
  have w480241 : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, w450716, IsFractionRing.lift_algebraMap]
    rfl
  have w777507 : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, w023991, IsFractionRing.lift_algebraMap]
    rfl
  have w825365 : ∀ x ∈ w508860 hM ρ, ∃ y, β y ∈ w508860 hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (w508860 hM ρ).toSubfield ≤
        ((w508860 hM ρ₁).toSubfield.comap β).map (α : w035694 →+* F) := by
      rw [w508860, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ w508860 hM ρ₁
          rw [w777507, w225531]
          exact (w508860 hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [w480241, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (w450659 hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (w450659 hM))) ∈ w508860 hM ρ₁
          rw [map_div₀, w777507, w777507, w727592, w727592]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (w450659 hM))) = _
          rw [map_div₀, w480241, w480241]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have w414837 : ∀ x : w508860 hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := w825365 x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : w508860 hM ρ →+* α.range :=
    ((w508860 hM ρ).val.toRingHom).codRestrict α.range w414837
  let φ' : w508860 hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have w049313 : ∀ (y : w035694) (x : w508860 hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have w905221 : ∀ x, φ' x ∈ w508860 hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := w825365 x x.2
    rw [w049313 y x hxy.symm]
    exact hy
  let φ : w508860 hM ρ →+* w508860 hM ρ₁ := φ'.codRestrict _ w905221
  have w169502 : ∀ (y : w035694) (x : w508860 hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    w049313
  have w316684 : φ.comp (algebraMap L (w508860 hM ρ)) =
      (algebraMap L₁ (w508860 hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [w169502 (π (C a)) _ (by rw [w480241, hC]; rfl), w777507, w225531]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, w784983, w077858, w316684, ?_, ?_⟩
  · have hb : (algebraMap L (w508860 hM ρ)).toAlgebra =
        (inferInstance : Algebra L (w508860 hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine w945861 _ _ φ w316684 fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (w508860 hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (w508860 hM ρ₁)) ∪
          Set.range φ)).map (w508860 hM ρ₁).val.toRingHom := by
      have hadj : (w508860 hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (w944897 hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (w944897 hM ρ c) : F₁) = _
        rw [w169502 (π (X c) / π (X (w450659 hM))) _
          (by rw [map_div₀, w480241, w480241]; rfl), map_div₀, w777507, w777507, w727592, w727592]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end w439130.w611278
