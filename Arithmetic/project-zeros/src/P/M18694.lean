module

public import P.M82919

@[expose] public section

namespace w920300.v335278

open NumberField NumberField.InfinitePlace IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace w794594

open scoped Classical

variable {F : Type} [Field F] [NumberField F] [Algebra F M]

theorem w995254 (σ : Gal(M/ℚ)) :
    σ ∈ w229611 F M ↔ ∀ a : F, σ (algebraMap F M a) = algebraMap F M a :=
  Iff.rfl

noncomputable def w315691 (φ : M →+* ℂ) (x : Gal(M/ℚ)) : F →+* ℂ :=
  (φ.comp (x : M →+* M)).comp (algebraMap F M)

theorem w097328 (φ : M →+* ℂ) (x : Gal(M/ℚ)) (a : F) :
    w315691 (F := F) φ x a = φ (x (algebraMap F M a)) :=
  rfl

theorem w086282 (φ : M →+* ℂ) (x y : Gal(M/ℚ)) :
    w315691 (F := F) φ x = w315691 φ y ↔ x⁻¹ * y ∈ w229611 F M := by
  rw [w995254]
  constructor
  · intro h a
    have h2 : x (algebraMap F M a) = y (algebraMap F M a) := φ.injective (RingHom.congr_fun h a)
    change x.symm (y (algebraMap F M a)) = algebraMap F M a
    rw [← h2]
    exact x.symm_apply_apply _
  · intro h
    ext a
    rw [w097328, w097328]
    have h2 : x.symm (y (algebraMap F M a)) = algebraMap F M a := h a
    congr 1
    calc x (algebraMap F M a) = x (x.symm (y (algebraMap F M a))) := by rw [h2]
      _ = y (algebraMap F M a) := x.apply_symm_apply _

theorem w747382 (φ : M →+* ℂ) (x₀ : Gal(M/ℚ)) :
    Nat.card {x : Gal(M/ℚ) // w315691 (F := F) φ x = w315691 φ x₀} = Nat.card (w229611 F M) :=
  Nat.card_congr
    { toFun := fun x => ⟨x₀⁻¹ * x.1, (w086282 φ x₀ x.1).1 x.2.symm⟩
      invFun := fun h => ⟨x₀ * h.1, ((w086282 φ x₀ (x₀ * h.1)).2 (by simpa using h.2)).symm⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }

theorem w328736 (φ : M →+* ℂ) (η : F →+* ℂ) : ∃ x : Gal(M/ℚ), w315691 φ x = η := by
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.lift M η) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  ext a
  exact (RingHom.congr_fun hσ (algebraMap F M a)).trans
    (RingHom.congr_fun (ComplexEmbedding.lift_comp_algebraMap M η) a)

theorem w756030 (φ : M →+* ℂ) (f : (F →+* ℂ) → ℂ) :
    ∑ x : Gal(M/ℚ), f (w315691 φ x) = (Nat.card (w229611 F M) : ℂ) * ∑ η : F →+* ℂ, f η := by
  rw [← Fintype.sum_fiberwise (w315691 (F := F) φ) (fun x => f (w315691 φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  obtain ⟨x₀, rfl⟩ := w328736 (F := F) φ η
  rw [Finset.sum_congr rfl fun i _ => congrArg f i.2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, w747382, nsmul_eq_mul]

theorem w358497 (φ : M →+* ℂ) {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Gal(M/ℚ)) :
    x⁻¹ * τ * x ∈ w229611 F M ↔ ComplexEmbedding.IsReal (w315691 (F := F) φ x) := by
  have hc := hτ.comp x
  have key : ∀ a : F, star (w315691 (F := F) φ x a) =
      φ (x ((x⁻¹ * τ * x) (algebraMap F M a))) := fun a => (hc.eq (algebraMap F M a)).symm
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, w995254]
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply, starRingEnd_apply, key]
  exact ⟨fun h a => by rw [h a, w097328],
    fun h a => (φ.comp (x : M →+* M)).injective (by simpa [w097328] using h a)⟩

noncomputable def w034309 (c : w043154 F) (η : F →+* ℂ) : ℂ :=
  if hη : ComplexEmbedding.IsReal η then (if mkReal ⟨η, hη⟩ ∈ c.w340140 then -1 else 1) else 0

theorem w510315 {ψ : Gal(M/F) →* ℂˣ} {c : w043154 F} (hc : w049617 ψ c) (φ : M →+* ℂ)
    {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ) (x : Gal(M/ℚ)) :
    (if h : x⁻¹ * τ * x ∈ w229611 F M then ((w903081 ψ ⟨x⁻¹ * τ * x, h⟩ : ℂˣ) : ℂ) else 0) =
      w034309 c (w315691 φ x) := by
  by_cases h : x⁻¹ * τ * x ∈ w229611 F M
  · have hr := (w358497 φ hτ x).1 h
    rw [dif_pos h, w034309, dif_pos hr]
    have hconj : ComplexEmbedding.IsConj (φ.comp (x : M →+* M))
        (w648734 (K := F) ⟨x⁻¹ * τ * x, h⟩) := by
      have h3 := hτ.comp x
      ext y
      exact RingHom.congr_fun h3 y
    have w246726 : (φ.comp (x : M →+* M)).comp (algebraMap F M) =
        (mkReal ⟨w315691 φ x, hr⟩ : {v : InfinitePlace F // v.IsReal}).1.embedding := by
      rw [mkReal_coe]
      exact (embedding_mk_eq_of_isReal hr).symm
    change ((ψ (w648734 ⟨x⁻¹ * τ * x, h⟩) : ℂˣ) : ℂ) = _
    generalize w648734 (K := F) ⟨x⁻¹ * τ * x, h⟩ = τ' at hconj ⊢
    have hiff := hc (mkReal ⟨w315691 φ x, hr⟩) (φ.comp (x : M →+* M)) τ' w246726 hconj
    have hsq : τ' * τ' = 1 := AlgEquiv.ext fun y => ComplexEmbedding.isConj_apply_apply hconj y
    have hu : ((ψ τ' : ℂˣ) : ℂ) * ((ψ τ' : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    split_ifs with hA
    · rcases mul_self_eq_one_iff.1 hu with h1 | h1
      · exact absurd (Units.val_eq_one.1 h1) (hiff.1 hA)
      · exact h1
    · have h1 : ψ τ' = 1 := by
        by_contra w713276
        exact hA (hiff.2 w713276)
      rw [h1, Units.val_one]
  · rw [dif_neg h, w034309, dif_neg (mt (w358497 φ hτ x).2 h)]

theorem w907274 (c : w043154 F) :
    ∑ η : F →+* ℂ, w034309 c η = (nrRealPlaces F : ℂ) - 2 * c.w340140.card := by
  rw [← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal (w034309 c)]
  have h2 : ∑ a : {η : F →+* ℂ // ¬ComplexEmbedding.IsReal η}, w034309 c a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [w034309, dif_neg a.2]
  have h1 : ∑ a : {η : F →+* ℂ // ComplexEmbedding.IsReal η}, w034309 c a.1 =
      ∑ w : {w : InfinitePlace F // w.IsReal}, (if w ∈ c.w340140 then (-1 : ℂ) else 1) := by
    rw [← Equiv.sum_comp mkReal]
    exact Finset.sum_congr rfl fun a _ => by rw [w034309, dif_pos a.2]
  have h3 : ∀ w : {w : InfinitePlace F // w.IsReal},
      (if w ∈ c.w340140 then (-1 : ℂ) else 1) = 1 - 2 * (if w ∈ c.w340140 then 1 else 0) := by
    intro w
    split_ifs <;> ring
  rw [h1, h2, add_zero, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

end w794594

open w794594 in
theorem w218630 {F : Type} [Field F] [NumberField F] [Algebra F M] (ψ : Gal(M/F) →* ℂˣ)
    (c : w043154 F) (hc : w049617 ψ c) (φ : M →+* ℂ) (τ : Gal(M/ℚ))
    (hτ : ComplexEmbedding.IsConj φ τ) :
    ((nrRealPlaces F - c.w340140.card + nrComplexPlaces F : ℕ) : ℂ) =
        (w780900 (w229611 F M) (w903081 ψ) 1 + w780900 (w229611 F M) (w903081 ψ) τ) / 2 ∧
      ((c.w340140.card + nrComplexPlaces F : ℕ) : ℂ) =
        (w780900 (w229611 F M) (w903081 ψ) 1 - w780900 (w229611 F M) (w903081 ψ) τ) / 2 := by
  classical
  have hH : (Nat.card (w229611 F M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have w509497 : w780900 (w229611 F M) (w903081 ψ) τ =
      (nrRealPlaces F : ℂ) - 2 * c.w340140.card := by
    simp only [w780900, w376962]
    rw [Finset.sum_congr rfl fun x _ => w510315 hc φ hτ x, w756030 φ (w034309 c), w907274,
      ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have w936119 : w780900 (w229611 F M) (w903081 ψ) 1 =
      (nrRealPlaces F : ℂ) + 2 * nrComplexPlaces F := by
    simp only [w780900, w376962]
    have w220495 : ∀ x : Gal(M/ℚ),
        (if h : x⁻¹ * 1 * x ∈ w229611 F M then ((w903081 ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
          (fun _ => (1 : ℂ)) (w315691 (F := F) φ x) := by
      intro x
      have hm : x⁻¹ * 1 * x ∈ w229611 F M := by simp
      rw [dif_pos hm]
      have h1 : (⟨x⁻¹ * 1 * x, hm⟩ : w229611 F M) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun x _ => w220495 x, w756030 (F := F) φ (fun _ => (1 : ℂ)), ← mul_assoc, inv_mul_cancel₀ hH,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Embeddings.card, ← card_add_two_mul_card_eq_rank]
    push_cast
    ring
  have hA : c.w340140.card ≤ nrRealPlaces F :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  rw [w936119, w509497]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hA]
    ring
  · push_cast
    ring

end w920300.v335278
