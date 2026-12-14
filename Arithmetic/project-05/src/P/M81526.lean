module
public import P.M77372
public import P.M70189
public import P.M50592

@[expose] public section

noncomputable section
namespace w387988.w430892.w458448
open Module MvPolynomial

def w798836 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem w694425 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : w798836 τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w075495 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w047529 (ω : w473788 ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.v080867 a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.v080867 a o z (w798836 τ D)) := by
  simp only [map_sum, map_smul, w473788.v080867, map_mul, w694425, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (w075495 ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem w803754 (ω : w473788 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {w737203 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.v080867 a o' η D =
        ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.v080867 a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) (w798836 τ D)) := fun i => by
    have := w047529 ω lam τ D w737203 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (w798836 τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [w047529 ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) (w798836 τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [w694425, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem w085128 (ω : w473788 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.v080867 a o z D) = ∑ a, lam i a • ω.v080867 a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    w178686.w118507 ω _ o z D D' h]

theorem w653276 [CharZero k] (hρ : v178736 ρ) {ω : w473788 ρ} (G : ω.w606158)
    (w217862 : ω.v862333) (hIS : w794795)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {w737203 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a w737203 x v = 0) (c : K)
    {w696705 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.w402805 w696705 η)
    (w293111 : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (w282593 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.v080867 a w696705 η D =
        ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.w402805 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.v080867 a o' y D') = n • ∑ a, lam i a • ω.v080867 a w737203 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        w737083 ω.Λ O fun l => algebraMap C K (y l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.w402805 w696705 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := w075495 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := w473788.v294081.w345183 (ω := ω) hρ hη₁.2.2
    ⟨w696705, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := w178686.w806299 hρ G (C := K) (P₁ : G.v294081 K₁)
  obtain ⟨o', w437723, w275887, w611094⟩ := w473788.v294081.w940428 hρ (Q : ω.v294081 K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ w855932 w753043 using hτ
  have hconj := fun σ D => w803754 ω lam w282593 (τ σ) (w855932 σ) D
  have w411594 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).v753664 fun l => τ σ (η l) := fun σ => by
    have h := G.w508735 hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => w753043 σ l
    rwa [e] at h
  have w003287 : ∀ σ : K₁ →ₐ[K] L, ω.w402805 w696705 fun l => τ σ (η l) := fun σ =>
    w178686.w864281 (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have w365541 : ∀ (w764856 : Derivation E L L) a, ω.v080867 a o' (fun l => algebraMap K L (w437723 l)) w764856 =
      ∑ σ : K₁ →ₐ[K] L, ω.v080867 a w696705 (fun l => τ σ (η l)) w764856 := by
    intro w764856 a
    have h1 := G.w326862 hρ a (w764856.restrictScalars k) (G.w508735 hρ (IsScalarTower.toAlgHom k K L) w611094)
      (w178686.w864281 _ w275887)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.w326862 hρ a (w764856.restrictScalars k) (w411594 σ) (w003287 σ)
  have hsum : ∀ (w764856 : Derivation E L L) i, ∑ a, lam i a • ω.v080867 a o' (fun l => algebraMap K L (w437723 l)) w764856 =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w764856 := by
    intro w764856 i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.v080867 a w696705 (fun l => τ σ (η l)) w764856 := by
          simp only [w365541, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w764856 :=
          Finset.sum_congr rfl fun σ _ => (hconj σ w764856).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  have w567796 : ∀ l, w437723 l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨w479769, w263956⟩ := w671996.w924966 (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w479769 = 0 := fun i => by
      rw [← w085128 ω lam w737203 x v w479769 w263956 i, hxv v i, map_zero]
    have w107972 : ∀ a, ω.v080867 a o' w437723 v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← w178686.w118507 ω a o' w437723 v w479769 w263956, w365541 w479769 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ w479769).2 hvx l, mul_zero]
    exact w217862 K o' w437723 w275887 (v.restrictScalars k) w107972 l
  choose y hy using w567796
  have w315725 : (fun l => algebraMap C K (y l)) = w437723 := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨w275887.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact w275887.2.1)
  · have e := w075495 (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) w315725).trans (w275887.2.2 i)
  · intro D D' w704827 i
    obtain ⟨w764856, hDL⟩ := w671996.w924966 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.v080867 a o' y D') =
        ∑ a, lam i a • ω.v080867 a o' (fun l => algebraMap C K (y l)) D :=
      w085128 ω lam o' y D' D w704827 i
    rw [e1, w315725, w085128 ω lam o' w437723 D w764856 hDL i, hsum w764856 i, map_nsmul,
      w085128 ω lam w737203 x D w764856 hDL i]
  · intro O hE w538510 hc
    obtain ⟨O', w494166⟩ := w792549 (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← w494166] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have w000107 : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (w411594 σ)).2 ⟨w696705, hη.1, ?_, fun l => ?_⟩
      · rw [(w003287 σ).2.1]; exact one_ne_zero
      · rw [(w003287 σ).2.1, div_one]
        have := w293111 (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [w855932]
          exact hmem _ (w538510 l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, w855932, ← map_inv₀]
          exact hmem _ hc
    have w465117 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => w000107 σ
    obtain ⟨b, hb, w055743, hbl⟩ := (hH _ _ (G.w508735 hρ _ w611094)).1 w465117
    rw [w315725]
    refine ⟨b, hb, fun h => w055743 (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← w494166, ValuationSubring.mem_comap, map_div₀]
    exact this

end w387988.w430892.w458448
