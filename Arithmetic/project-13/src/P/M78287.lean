import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def w294565 (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma w447375 (i : (v : φ) → Fin (a v)) (v : φ) : w294565 a i v = i v := by
  simp [w294565]

private lemma w788774 : Function.Injective (w294565 a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← w447375 a i v, ← w447375 a j v, h]

private lemma w991414 [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B)
    (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (w294565 a i) (c i)).coeff (w294565 a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (w788774 a).eq_iff]
  simp

private lemma w378897 [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (w294565 a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [w447375]; exact (i v).isLt) hm

private lemma w140011 [DecidableEq φ] {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (w294565 a i) (R.coeff (w294565 a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = w294565 a fun v => ⟨m v, hm v⟩ := by ext v; rw [w447375]
    rw [this, w991414]
  · rw [w378897 a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def w356453 : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma w219578 [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (w294565 a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (w294565 a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial,
      mul_one]

private def w655348 [DecidableEq φ] (hG : w356453 a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (w294565 a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [w219578, Ideal.Quotient.eq_zero_iff_mem] at hc
      have w046396 : ∀ β ∈ (∑ i, monomial (w294565 a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (w378897 a c h)
      have hP : ∑ i, monomial (w294565 a i) (c i) = 0 :=
        (hG _).unique ⟨w046396, by rw [sub_self]; exact zero_mem _⟩
            ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← w991414 a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, w736285⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (w294565 a i), by
        rw [w219578, w140011 a hR]; exact (Ideal.Quotient.eq.mpr w736285).symm⟩

private lemma w003954 [DecidableEq φ] (hG : w356453 a G)
    (c : ((v : φ) → Fin (a v)) → B) :
    w655348 a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (w294565 a i) (c i)) :=
  w219578 a G c

private def w487368 [DecidableEq φ] (hG : w356453 a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (w655348 a G hG).symm

private lemma w632283 [DecidableEq φ] (hG : w356453 a G)
    (i : (v : φ) → Fin (a v)) :
    w487368 a G hG i = Ideal.Quotient.mk _ (monomial (w294565 a i) (1 : B)) := by
  simp only [w487368, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [w003954]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
      Pi.single_eq_same]

private lemma w562559 [DecidableEq φ] (hG : w356453 a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (w736285 : F - R ∈ Ideal.span (Set.range G))
    (i : (v : φ) → Fin (a v)) :
    (w487368 a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i =
        R.coeff (w294565 a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      w655348 a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (w294565 a i)) := by
    rw [w003954, w140011 a hR]
    exact Ideal.Quotient.eq.mpr w736285
  rw [w487368, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def w979003 (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma w979003.v665726 (c y : ℕ) :
    w979003 w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma w979003.v122109 : w979003 w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma w979003.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : w979003 w c y P)
    (hQ : w979003 w c y Q) : w979003 w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma w979003.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : w979003 w c₁ y₁ P) (hQ : w979003 w c₂ y₂ Q) :
        w979003 w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma w979003.v566596 {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : w979003 w c y P) : w979003 w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma w979003.v078602 {ι : Type} (s : Finset ι) {c y : ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, w979003 w c y (P j)) : w979003 w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w979003.v665726 w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma w979003.v227210 {ι : Type} (s : Finset ι) {c y : ι → ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, w979003 w (c j) (y j) (P j)) :
    w979003 w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w979003.v122109 w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma w588639 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (w356441 τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [w356441, coeff_C_mul, coeff_map, mul_comm]

private lemma w366085 {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((w356441 τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [w588639, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem w657301 : w222860 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ w513829
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, w214873, w344011⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + w356441 τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((w356441 τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.w384247 Q hQ) β m (w366085 hm)
  have w317217 : w755146 (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have w713276 : (w356441 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((w356441 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact w713276 (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have w089497 : ∀ v, w635421 w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : w356453 a G := hU φ _ (w ∘ f) a g G w317217
  let g₀ := w356441 τ f₀
  have w168374 : ∀ i : (v : φ) → Fin (a v), w635421 w (w ∘ f) (g₀ * monomial (w294565 a i) 1)
      (γ + weight (w ∘ f) (w294565 a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - w294565 a i) + weight (w ∘ f)
          (w294565 a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R w832503 w465604 w675626 using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (w294565 a i) 1) w317217 w089497 (w168374 i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K))
      (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (w487368 a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (w294565 a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, w632283, ← map_mul,
        w562559 a G hG (w832503 i) (w465604 i)]
  have w557112 : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (w294565 a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (w487368 a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, w624850⟩ := Ideal.mem_span_insert.mp w344011
  have w462571 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (w487368 a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, w624850, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have w251654 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, w462571, Polynomial.leadingCoeff_mul]
  have w713276 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have w221876 : N.leadingCoeff ≠ 0 := fun h0 => w713276 (by rw [w251654, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ w713276 (Subalgebra.pow_mem _ w214873 _) (Dvd.intro_left _ w251654.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact
                                         J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have w024063 : ∀ Q ∈ U, w356441 τ Q ∈ I := fun Q hQ β hβ => by
    rw [w588639]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (w513829 Q hQ β hβ))
  have w669937 : ∀ v, G v ∈ I := fun v β hβ => by
    have w713276 : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [w713276, ite_false, zero_add]
    exact w024063 _ (hh v) β hβ
  have w477261 : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact w669937 v)
  have w800715 : ∀ i' i, weight (w ∘ f) (w294565 a i') ≤ δ → (R i).coeff (w294565 a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (w294565 a i) 1 ∈ I := I.mul_mem_right _ (w024063 f₀ hf₀)
    have h₂ := I.sub_mem h₁ (w477261 (w465604 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (w294565 a i) ≤ δ
  have w333736 : N ∈ J' ^ L.card := by
    rw [w557112]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i =>
        weight (w ∘ f) (w294565 a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (w294565 a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => w800715 _ _ (Finset.mem_filter.mp hi).2
  have w806785 : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact w333736
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (w788774 a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (w294565 a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [w447375]
        rwa [this]
      · ext v; rw [w447375]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have w226332 : w979003 w (∑ i, weight (w ∘ f) (w294565 a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (w294565 a i)) N := by
    rw [w557112]
    refine w979003.v078602 _ fun π _ => w979003.v566596 _ ?_
    have := w979003.v227210 Finset.univ (c := fun i => weight (w ∘ f) (w294565 a (π i)))
      (y := fun i => γ + weight (w ∘ f) (w294565 a i)) fun i _ => fun j m hm => w675626 i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (w294565 a i)), Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, w221876, hRS, by rw [hρ]; exact w806785, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (w226332 N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end w439130.w846084
