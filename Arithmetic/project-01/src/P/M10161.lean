module
public import P.M50325

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w500779 {K : Type} [Field K]
    (V : ValuationSubring K) (x : K) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← V.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

private theorem w400547 {K M : Type} [Field K] [Field M]
    (V : ValuationSubring M) (f : K →+* M) (x : K) :
    (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  rw [w500779, w500779,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem w753487 {K M : Type} [Field K] [Field M] (f : K →+* M)
    (W : ValuationSubring K) : ∃ U : ValuationSubring M, U.comap f = W := by
  obtain ⟨U, h, hloc⟩ := (LocalSubring.map f W.toLocalSubring).exists_le_valuationSubring
  refine ⟨U, le_antisymm (fun x hx => ?_) (fun x hx => h ⟨x, hx, rfl⟩)⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra hxW
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
  have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
  let a : (LocalSubring.map f W.toLocalSubring).toSubring := ⟨f x⁻¹, x⁻¹, hinv, rfl⟩
  have hunit : IsUnit (Subring.inclusion h a) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, ?_⟩
    ext
    simp [a, map_inv₀, hx0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit a hunit).exists_right_inv
  obtain ⟨w, hw, hwb⟩ := b.2
  have hab : f x⁻¹ * f w = 1 := by
    have := congrArg Subtype.val hb
    simpa [a, hwb] using this
  rw [← map_mul, map_eq_one_iff f f.injective, inv_mul_eq_one₀ hx0] at hab
  exact hxW (hab ▸ hw)

private theorem w035784 (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ U₂ : ValuationSubring N)
    (hU : U₁.comap (algebraMap F N) = U₂.comap (algebraMap F N))
    (p : Polynomial F) (y : N) (hp : p.Monic) (w840784 : ∀ i, p.coeff i ∈ U₁.comap (algebraMap F N))
    (hpy : Polynomial.aeval y p = 0) (h₁ : U₁.valuation y < 1) (h₂ : U₂.valuation (1 + y) < 1) :
    ∃ z : N, (∀ τ : N ≃ₐ[F] N, U₁.valuation (τ z) ≤ 1) ∧ U₁.valuation (z - 1) < 1 ∧
      (∀ τ : N ≃ₐ[F] N, τ z ≠ z → U₁.valuation (τ z) < 1) ∧ U₂.valuation z < 1 := by
  classical
  set A := U₁.comap (algebraMap F N) with w948971
  let _ : Algebra A N := ((algebraMap F N).comp A.subtype).toAlgebra
  have : Fintype (N ≃ₐ[F] N) := Fintype.ofFinite _
  have hconj : ∀ (σ : N ≃ₐ[F] N) (x : N), IsIntegral A x → IsIntegral A (σ x) := by
    intro σ x hx
    let σA : N →ₐ[A] N :=
      { (σ : N →+* N) with commutes' := fun a => σ.commutes (a : F) }
    exact hx.map σA
  have w775804 : ∀ U : ValuationSubring N, U.comap (algebraMap F N) = A → ∀ x : N,
      IsIntegral A x → x ∈ U := by
    intro U w767853 x hx
    let ψ : A →+* U := ((algebraMap F N).comp A.subtype).codRestrict U (fun a => by
      have h : (a : F) ∈ U.comap (algebraMap F N) := by rw [w767853]; exact a.2
      exact h)
    obtain ⟨q, hq, w255491⟩ := hx
    have hint : IsIntegral U x := ⟨q.map ψ, hq.map ψ, by rw [Polynomial.eval₂_map]; exact w255491⟩
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hu ▸ u.2
  have hy : IsIntegral A y := by
    have hl : p ∈ Polynomial.lifts A.subtype :=
      (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, w840784 n⟩, rfl⟩
    obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
    refine ⟨q, hqm, ?_⟩
    have h := hpy
    rw [Polynomial.aeval_def, ← hqp, Polynomial.eval₂_map] at h
    exact h
  let C := integralClosure A N
  let ψ : (N ≃ₐ[F] N) → (U : ValuationSubring N) → U.comap (algebraMap F N) = A → (C →+* U) :=
    fun σ U w767853 => ((σ : N →+* N).comp C.val.toRingHom).codRestrict U
      (fun x => w775804 U w767853 _ (hconj σ _ x.2))
  let J : (N ≃ₐ[F] N) → (U : ValuationSubring N) → U.comap (algebraMap F N) = A → Ideal C :=
    fun σ U w767853 => (IsLocalRing.maximalIdeal U).comap (ψ σ U w767853)
  have w924582 : ∀ σ U w767853 (x : C), x ∈ J σ U w767853 ↔ U.valuation (σ x) < 1 :=
    fun σ U w767853 x => ValuationSubring.valuation_lt_one_iff U (ψ σ U w767853 x)
  have hmax : ∀ σ U w767853, (J σ U w767853).IsMaximal := by
    intro σ U w767853
    have : (J σ U w767853).IsPrime := Ideal.comap_isPrime _ _
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A C)
      (fun x => Algebra.IsIntegral.isIntegral (R := A) x) _ ?_
    have hc : (J σ U w767853).comap (algebraMap A C) = IsLocalRing.maximalIdeal A := by
      ext a
      rw [Ideal.mem_comap, w924582 σ U w767853, ValuationSubring.valuation_lt_one_iff]
      have h := w400547 U (algebraMap F N) (a : F)
      rw [w767853] at h
      rw [h]
      have h2 : σ ((algebraMap A C a : C) : N) = algebraMap F N (a : F) := σ.commutes (a : F)
      rw [h2]
    rw [hc]
    exact IsLocalRing.maximalIdeal.isMaximal A
  let D : Subgroup (N ≃ₐ[F] N) :=
    { carrier := {σ | ∀ x : C, U₁.valuation (σ x) < 1 ↔ U₁.valuation (x : N) < 1}
      mul_mem' := fun {σ τ} hσ hτ x => by
        have h := hσ ⟨τ x, hconj τ _ x.2⟩
        simp only [AlgEquiv.mul_apply] at h ⊢
        rw [h, hτ x]
      one_mem' := fun x => by simp
      inv_mem' := fun {σ} hσ x => by
        have h := hσ ⟨σ⁻¹ x, hconj _ _ x.2⟩
        simp only at h ⊢
        rw [← h, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] }
  have w701051 : ∀ σ, σ ∈ D ↔ ∀ x : C, U₁.valuation (σ x) < 1 ↔ U₁.valuation (x : N) < 1 :=
    fun σ => Iff.rfl
  let n₁ := J 1 U₁ rfl
  let K : Option (N ≃ₐ[F] N) → Ideal C :=
    fun o => o.elim (J 1 U₂ hU.symm) (fun τ => if τ ∈ D then ⊤ else J τ U₁ rfl)
  have hcop : ∀ o ∈ (Finset.univ : Finset (Option (N ≃ₐ[F] N))), n₁ ⊔ K o = ⊤ := by
    rintro (_ | τ) -
    · refine Ideal.IsMaximal.coprime_of_ne (hmax 1 U₁ rfl) (hmax 1 U₂ hU.symm) ?_
      intro heq
      have hmem : (1 + ⟨y, hy⟩ : C) ∈ J 1 U₂ hU.symm := by
        rw [w924582 1 U₂ hU.symm]; simpa using h₂
      have w455385 : (1 + ⟨y, hy⟩ : C) ∈ n₁ := by rw [heq]; exact hmem
      rw [w924582 1 U₁ rfl] at w455385
      simp only [AlgEquiv.one_apply] at w455385
      have h3 := U₁.valuation.map_sub ((1 + ⟨y, hy⟩ : C) : N) y
      have h4 : U₁.valuation (((1 + ⟨y, hy⟩ : C) : N) - y) = 1 := by simp
      rw [h4] at h3
      exact absurd (lt_of_le_of_lt h3 (max_lt w455385 h₁)) (lt_irrefl _)
    · by_cases hτ : τ ∈ D
      · simp [K, hτ]
      · simp only [K, Option.elim, hτ, ite_false]
        refine Ideal.IsMaximal.coprime_of_ne (hmax 1 U₁ rfl) (hmax τ U₁ rfl) ?_
        intro heq
        apply hτ
        intro x
        rw [← w924582 τ U₁ rfl x, ← heq, w924582 1 U₁ rfl x, AlgEquiv.one_apply]
  have htop := Ideal.sup_iInf_eq_top hcop
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : C) ∈ _)
  have w791419 : ∀ o, b ∈ K o := fun o => by
    have h := (Submodule.mem_iInf _).mp hb o
    exact (Submodule.mem_iInf _).mp h (Finset.mem_univ o)
  have hb1 : U₁.valuation ((b : N) - 1) < 1 := by
    have h : b - 1 ∈ n₁ := by
      have : b - 1 = -a := by rw [← hab]; ring
      rw [this]; exact n₁.neg_mem ha
    have h' := (w924582 1 U₁ rfl _).mp h
    simpa using h'
  have hb2 : b ∈ J 1 U₂ hU.symm := w791419 none
  have w924906 : ∀ τ, τ ∉ D → b ∈ J τ U₁ rfl := fun τ hτ => by
    have h := w791419 (some τ)
    simpa [K, hτ] using h
  let w391106 : (N ≃ₐ[F] N) → C → C := fun σ x => ⟨σ x, hconj σ _ x.2⟩
  let w977481 : C := ∏ δ : D, w391106 δ b
  have hzC : (w977481 : N) = ∏ δ : D, (δ : N ≃ₐ[F] N) (b : N) := by
    simp only [w977481, w391106]
    rw [SubmonoidClass.coe_finsetProd]
  have w313138 : ∀ I : Ideal C, b ∈ I → w977481 ∈ I := by
    intro I hI
    have h1 : w391106 (1 : D) b = b := Subtype.ext (by simp [w391106])
    simp only [w977481]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : D)), h1]
    exact I.mul_mem_left _ hI
  refine ⟨w977481, fun τ => ?_, ?_, fun τ w445545 => ?_, ?_⟩
  · exact (U₁.valuation_le_one_iff _).mpr (w775804 U₁ rfl _ (hconj τ _ w977481.2))
  · have h : w977481 - 1 ∈ n₁ := by
      rw [← Ideal.Quotient.eq]
      simp only [w977481, map_prod, map_one]
      refine Finset.prod_eq_one fun δ _ => ?_
      rw [← map_one (Ideal.Quotient.mk n₁), Ideal.Quotient.eq, w924582 1 U₁ rfl, AlgEquiv.one_apply]
      have hδ := (w701051 δ).mp δ.2 (b - 1)
      simp only [w391106, Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one] at hδ ⊢
      exact hδ.mpr hb1
    have h' := (w924582 1 U₁ rfl _).mp h
    simpa using h'
  · by_cases hτ : τ ∈ D
    · exfalso
      apply w445545
      rw [hzC, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : D)) _ _
        (fun δ => by simp [AlgEquiv.mul_apply])
    · exact (w924582 τ U₁ rfl w977481).mp (w313138 _ (w924906 τ hτ))
  · have h := (w924582 1 U₂ hU.symm w977481).mp (w313138 _ hb2)
    simpa using h

private theorem w012679 (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ : ValuationSubring N)
    (hA : HenselianLocalRing (U₁.comap (algebraMap F N))) (z : N)
    (hz : ∀ τ : N ≃ₐ[F] N, U₁.valuation (τ z) ≤ 1) (w922698 : U₁.valuation (z - 1) < 1)
    (w007372 : ∀ τ : N ≃ₐ[F] N, τ z ≠ z → U₁.valuation (τ z) < 1) :
    ∃ a : F, algebraMap F N a = z := by
  classical
  set A := U₁.comap (algebraMap F N) with w948971
  have hmem : ∀ τ : N ≃ₐ[F] N, τ • z ∈ U₁ := fun τ => (U₁.valuation_le_one_iff _).1 (hz τ)
  have hr : ∀ q : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z,
      MulAction.ofQuotientStabilizer (N ≃ₐ[F] N) z q ∈ U₁ := by
    intro q
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.ofQuotientStabilizer_mk]
    exact hmem τ
  let r : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z → U₁ := fun q => ⟨_, hr q⟩
  let g₁ : Polynomial U₁ := ∏ q, (Polynomial.X - Polynomial.C (r q))
  have hg₁ : g₁.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hg : g₁.map U₁.subtype = prodXSubSMul (N ≃ₐ[F] N) N z := by
    unfold prodXSubSMul
    rw [Polynomial.map_prod]
    congr 1
    funext q
    simp [r]
  set ρ := IsLocalRing.residue U₁
  set q₀ : (N ≃ₐ[F] N) ⧸ MulAction.stabilizer (N ≃ₐ[F] N) z := QuotientGroup.mk 1
  have hρ : ∀ q, ρ (r q) = if q = q₀ then 1 else 0 := by
    intro q
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    split_ifs with h
    · rw [← sub_eq_zero, ← map_one ρ, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      have : ((r (QuotientGroup.mk τ) - 1 : U₁) : N) = z - 1 := by
        show MulAction.ofQuotientStabilizer _ z (QuotientGroup.mk τ) - 1 = z - 1
        rw [h, MulAction.ofQuotientStabilizer_mk, one_smul]
      rw [this]
      exact w922698
    · rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      have w713276 : τ • z ≠ z := by
        intro he
        apply h
        rw [QuotientGroup.eq]
        simpa [MulAction.mem_stabilizer_iff] using he
      have := w007372 τ w713276
      simpa [r, MulAction.ofQuotientStabilizer_mk] using this
  have w640775 : g₁.map ρ = ∏ q, (Polynomial.X - Polynomial.C (if q = q₀ then (1 : _) else 0)) := by
    simp only [g₁, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hρ]
  have heval : (g₁.map ρ).eval 1 = 0 := by
    rw [w640775, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp)
  have hderiv : (Polynomial.derivative (g₁.map ρ)).eval 1 = 1 := by
    rw [w640775, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
    rw [Finset.prod_congr rfl
      (g := fun _ => (Polynomial.X : Polynomial (IsLocalRing.ResidueField U₁)))
      (fun q hq => by simp [Finset.ne_of_mem_erase hq]), Finset.prod_const]
    simp [Polynomial.derivative_mul]
  let ι : A →+* U₁ := ((algebraMap F N).comp (algebraMap A F)).codRestrict U₁ (fun a => a.2)
  have hlifts : g₁ ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hc : ((g₁.coeff n : U₁) : N) = (prodXSubSMul (N ≃ₐ[F] N) N z).coeff n := by
      rw [← hg, Polynomial.coeff_map]
      rfl
    obtain ⟨f, hf⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((g₁.coeff n : U₁) : N)).2
      (fun τ => by rw [hc]; exact prodXSubSMul.coeff _ _ z τ n)
    refine ⟨⟨f, ?_⟩, ?_⟩
    · rw [w948971, ValuationSubring.mem_comap, hf]
      exact (g₁.coeff n).2
    · apply Subtype.ext
      exact hf
  obtain ⟨g₀, hg₀, -, w607153⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hg₁
  have hmax : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A ↔ ρ (ι a) = 0 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact w400547 U₁ _ _
  have w000881 : ∀ (p : Polynomial A) (x : A), ρ (ι (p.eval x)) = ((p.map ι).map ρ).eval (ρ (ι x)) := by
    intro p x
    change (ρ.comp ι) (p.eval x) = ((p.map ι).map ρ).eval ((ρ.comp ι) x)
    rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  obtain ⟨a, ha, -⟩ := hA.is_henselian g₀ w607153 1 (by
      rw [hmax, w000881, map_one, map_one, hg₀]; exact heval) (by
      by_contra hu
      have h0 : g₀.derivative.eval 1 ∈ IsLocalRing.maximalIdeal A := hu
      rw [hmax, w000881, map_one, map_one, ← Polynomial.derivative_map, hg₀,
        ← Polynomial.derivative_map, hderiv] at h0
      exact one_ne_zero h0)
  have w432456 : g₁.eval (ι a) = 0 := by
    rw [← hg₀, Polynomial.eval_map, Polynomial.eval₂_hom, ha.eq_zero, map_zero]
  simp only [g₁, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at w432456
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 w432456
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  have hq' : algebraMap F N (a : F) = τ z := by
    have := congrArg Subtype.val (sub_eq_zero.1 hq)
    rw [show ((r (QuotientGroup.mk τ) : U₁) : N) = τ z by
      show MulAction.ofQuotientStabilizer (N ≃ₐ[F] N) z (QuotientGroup.mk τ) = τ z
      rw [MulAction.ofQuotientStabilizer_mk, AlgEquiv.smul_def]] at this
    exact this
  refine ⟨a, ?_⟩
  calc algebraMap F N (a : F) = τ.symm (algebraMap F N (a : F)) := (τ.symm.commutes _).symm
    _ = τ.symm (τ z) := by rw [hq']
    _ = z := τ.symm_apply_apply z

private theorem w759281 (F N : Type) [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (U₁ U₂ : ValuationSubring N)
    (hA : HenselianLocalRing (U₁.comap (algebraMap F N)))
    (hU : U₁.comap (algebraMap F N) = U₂.comap (algebraMap F N))
    (p : Polynomial F) (y : N) (hp : p.Monic) (w840784 : ∀ i, p.coeff i ∈ U₁.comap (algebraMap F N))
    (hpy : Polynomial.aeval y p = 0) (h₁ : U₁.valuation y < 1) (h₂ : U₂.valuation (1 + y) < 1) :
    False := by
  obtain ⟨z, w453528, w922698, w007372, hz2⟩ := w035784 F N U₁ U₂ hU p y hp w840784 hpy h₁ h₂
  obtain ⟨a, rfl⟩ := w012679 F N U₁ hA _ w453528 w922698 w007372
  have ha : U₁.valuation (algebraMap F N a) < 1 := by
    rw [← w400547, hU, w400547]; exact hz2
  have h := lt_of_le_of_lt (U₁.valuation.map_sub _ _) (max_lt ha w922698)
  rw [sub_sub_cancel, map_one] at h
  exact lt_irrefl _ h

theorem w956115 : w875205 := by
  intro F Ω _ _ _ W₁ W₂ hA hW p y hp w840784 hpy h₁ h₂
  classical
  have w726112 : IsIntegral F y := ⟨p, hp, by rwa [← Polynomial.aeval_def]⟩
  obtain ⟨g, w065373, m, hgm⟩ :=
    (minpoly.irreducible w726112).hasSeparableContraction (ringExpChar F)
  have := expChar_of_injective_algebraMap (algebraMap F Ω).injective (ringExpChar F)
  have hk : ringExpChar F ^ m ≠ 0 := pow_ne_zero _ (expChar_pos F (ringExpChar F)).ne'
  have w929076 : IsIntegral F (y ^ ringExpChar F ^ m) := w726112.pow _
  have w773616 : (minpoly F (y ^ ringExpChar F ^ m)).Separable :=
    w065373.of_dvd (minpoly.dvd F _ (by rw [← Polynomial.expand_aeval, hgm, minpoly.aeval]))
  have h₁' : W₁.valuation (y ^ ringExpChar F ^ m) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le h₁ hk
  have h₂' : W₂.valuation (1 + y ^ ringExpChar F ^ m) < 1 := by
    have : (1 + y) ^ ringExpChar F ^ m = 1 + y ^ ringExpChar F ^ m := by
      rw [add_pow_expChar_pow, one_pow]
    rw [← this, map_pow]; exact pow_lt_one₀ zero_le h₂ hk
  set A := W₁.comap (algebraMap F Ω) with w948971
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := .of_algebraMap_eq fun _ => rfl
  have hyA : IsIntegral A y := by
    obtain ⟨q, w157193, -, w368399⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap A F)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, w840784 n⟩, rfl⟩) hp
    exact ⟨q, w368399, by
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, w157193, hpy]⟩
  obtain ⟨q', w070913, hq'⟩ := hyA.pow (ringExpChar F ^ m)
  have hp' : (q'.map (algebraMap A F)).Monic := w070913.map _
  have w096144 : ∀ i, (q'.map (algebraMap A F)).coeff i ∈ A := fun i => by
    rw [Polynomial.coeff_map]; exact (q'.coeff i).2
  have w355526 : Polynomial.aeval (y ^ ringExpChar F ^ m) (q'.map (algebraMap A F)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hq']
  obtain ⟨V₁, hV₁⟩ := w753487 (algebraMap Ω (AlgebraicClosure Ω)) W₁
  obtain ⟨V₂, hV₂⟩ := w753487 (algebraMap Ω (AlgebraicClosure Ω)) W₂
  let N : IntermediateField F (AlgebraicClosure Ω) := IntermediateField.adjoin F
    ((minpoly F (y ^ ringExpChar F ^ m)).rootSet (AlgebraicClosure Ω))
  have : (minpoly F (y ^ ringExpChar F ^ m)).IsSplittingField F N :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional F N := Polynomial.IsSplittingField.finiteDimensional N
    (minpoly F (y ^ ringExpChar F ^ m))
  have : IsGalois F N := IsGalois.of_separable_splitting_field w773616
  let z : N := ⟨algebraMap Ω (AlgebraicClosure Ω) (y ^ ringExpChar F ^ m),
    IntermediateField.subset_adjoin F _ (by
      rw [Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero w929076, by rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval,
        map_zero]⟩)⟩
  have hz : algebraMap N (AlgebraicClosure Ω) z =
      algebraMap Ω (AlgebraicClosure Ω) (y ^ ringExpChar F ^ m) := rfl
  have hcomap : ∀ (V : ValuationSubring (AlgebraicClosure Ω)) (W : ValuationSubring Ω),
      V.comap (algebraMap Ω (AlgebraicClosure Ω)) = W →
      (V.comap (algebraMap N (AlgebraicClosure Ω))).comap (algebraMap F N) =
        W.comap (algebraMap F Ω) := by
    intro V W hVW
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq F N (AlgebraicClosure Ω),
      IsScalarTower.algebraMap_eq F Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hVW]
  have hc₁ := hcomap V₁ W₁ hV₁
  have hc₂ := hcomap V₂ W₂ hV₂
  refine w759281 F N (V₁.comap (algebraMap N (AlgebraicClosure Ω)))
    (V₂.comap (algebraMap N (AlgebraicClosure Ω))) (by rw [hc₁]; exact hA)
    (by rw [hc₁, hc₂]; exact hW)
    (q'.map (algebraMap A F)) z hp' (by rw [hc₁]; exact w096144) ?_ ?_ ?_
  · apply (algebraMap N (AlgebraicClosure Ω)).injective
    rw [← Polynomial.aeval_algebraMap_apply, hz, Polynomial.aeval_algebraMap_apply, w355526,
      map_zero, map_zero]
  · rw [w400547, hz, ← w400547, hV₁]; exact h₁'
  · rw [w400547, map_add, map_one, hz, ← map_one (algebraMap Ω _), ← map_add,
      ← w400547, hV₂]; exact h₂'

end w439130.w611278
