module
public import P.M38986
public import P.M58529
public import P.M50897
public import P.M79849
public import P.M63911
public import P.M39149
public import P.M85321
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private lemma w059295 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    w669031 L i τ M (Equiv.refl _) (fun _ => 1) = w798904 L i τ M := by
  unfold w669031 w798904
  congr 2
  funext c z
  simp

private lemma w385333 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hρ : w099430 L i τ M F ρ) :
    w977985.w192698 i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (w459582 g M τ hτ c).differentiableOn,
    w329383 w459582 w578327 g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (w935068 g M) L' →ₐ[L'] F'}

private lemma w478107 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w977985.w477323 i' τ (MvPolynomial.map (algebraMap L L') P) z =
      w977985.w477323 i τ P z := by
  simp only [w977985.w477323, w029429, MvPolynomial.eval₂_map, hi]

private lemma w131689 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (w935068 g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ w798904 L' i' τ M ↔
      P ∈ w798904 L i τ M := by
  simp only [w798904, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma v421055 (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ')
    (P : MvPolynomial (w935068 g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from w694965,
    show RingHom.ker ρ = _ from hρ]
  exact w131689 hi P

private def w954098 (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (w935068 g M) L' →ₐ[L'] F') (k : w508860 hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (w977985.w137020 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (w977985.w137020 k).choose_spec.choose)

private lemma w786123 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ')
    (k : w508860 hM ρ) {P Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    w954098 hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold w954098
  generalize_proofs h
  obtain ⟨w686030, hk₀⟩ := h.choose_spec.choose_spec
  have w541016 := (v421055 hi hρ w694965 h.choose_spec.choose).not.mpr w686030
  have hQ' := (v421055 hi hρ w694965 Q).not.mpr hQ
  rw [div_eq_div_iff w541016 hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff w686030 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (v421055 hi hρ w694965 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def w721285 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ') :
    w508860 hM ρ →+* F' where
  toFun := w954098 hM ρ ρ'
  map_one' := by
    change w954098 hM ρ ρ' 1 = 1
    rw [w786123 hi hρ w694965 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change w954098 hM ρ ρ' (a * b) = w954098 hM ρ ρ' a * w954098 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := w977985.w137020 a
    obtain ⟨P', Q', hQ', hb⟩ := w977985.w137020 b
    rw [w786123 hi hρ w694965 a hQ ha, w786123 hi hρ w694965 b hQ' hb,
      w786123 hi hρ w694965 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change w954098 hM ρ ρ' 0 = 0
    rw [w786123 hi hρ w694965 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change w954098 hM ρ ρ' (a + b) = w954098 hM ρ ρ' a + w954098 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := w977985.w137020 a
    obtain ⟨P', Q', hQ', hb⟩ := w977985.w137020 b
    have w544475 := (v421055 hi hρ w694965 Q).not.mpr hQ
    have w979041 := (v421055 hi hρ w694965 Q').not.mpr hQ'
    rw [w786123 hi hρ w694965 a hQ ha, w786123 hi hρ w694965 b hQ' hb,
      w786123 hi hρ w694965 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ w544475 w979041]
    simp only [map_add, map_mul]
    ring

private lemma w252273 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ') (a : L) :
    w721285 (hM := hM) hi hρ w694965 (algebraMap L (w508860 hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change w954098 hM ρ ρ' _ = _
  rw [w786123 hi hρ w694965 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma w546188 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ') (c : w935068 g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ w508860 hM ρ) :
    w721285 (hM := hM) hi hρ w694965 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change w954098 hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (w935068 g M) L) = 0
  · have w918091 := (v421055 hi hρ w694965 _).mpr h0
    rw [MvPolynomial.map_X] at w918091
    rw [w786123 hi hρ w694965 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), w918091]
    simp
  · rw [w786123 hi hρ w694965 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma w896744 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ')
    (k : w508860 hM ρ) : w721285 hi hρ w694965 k ∈ w508860 hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := w546188 (hM := hM) hi hρ w694965 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        w508860 hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : w508860 hM ρ) =
      algebraMap L (w508860 hM ρ) a from rfl, w252273 hi hρ w694965]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : w508860 hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : w508860 hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : w508860 hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def w400409 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ') :
    w508860 hM ρ →+* w508860 hM ρ' :=
  (w721285 hi hρ w694965).codRestrict _ (w896744 hi hρ w694965)

private lemma w832083 {hM : 0 < M} (hτ : w137641 τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : w099430 L i τ M F ρ) (w694965 : w099430 L' i' τ M F' ρ')
    (k : w508860 hM ρ) :
    ∀ᵐ z, w977985.w130615 i' τ ρ' ((w400409 hi hρ w694965 k : _) : F') z =
      w977985.w130615 i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := w977985.w137020 k
  have hQ' := (v421055 hi hρ w694965 Q).not.mpr hQ
  have h1 := w977985.w300931 (w385333 hτ hρ) hQ hk
  have h2 := w977985.w300931 (w385333 hτ w694965) hQ'
    (k := ((w400409 hi hρ w694965 k : _) : F')) (w786123 hi hρ w694965 k hQ hk)
  refine w977985.w290909 ?_
  filter_upwards [h1, h2] with z w922698 hz2
  rw [hz2.2, w922698.2, w478107 hi, w478107 hi]

end Lift

private lemma w031009 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (w713276 : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, w095346⟩ := Function.ne_iff.mp w713276
  have w906652 : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (w906652 j₀)).mul (w906652 j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ w095346, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma w153463 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma w010787 (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma w296009 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (w798904 L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M)
      (FractionRing (MvPolynomial (w935068 g M) L ⧸ w798904 L i τ M))).comp
      (Ideal.Quotient.mkₐ L (w798904 L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma w356551 {g M : ℕ} (hM : 0 < M) (w343671 : w969134 g M hM)
    (w882424 : w062723 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : w935068 g M → L}
    (hy : w046480 i (w667951 M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hρ : w099430 L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (w935068 g M) L' →ₐ[L'] F'} (w694965 : w099430 L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : w508860 hM ρ) : F) z = 0) :
    ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : w046480 i' (w667951 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have w799057 : w211016 L' i' τ M := by
    refine le_antisymm ?_ (w882424 τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [w798904, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * w692027 i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((w400409 hi hρ w694965 (r j) : w508860 hM ρ') : F') z = 0 := by
    have w264725 := ae_all_iff.mpr fun j => w832083 hτ hi hρ w694965 (r j)
    filter_upwards [hz, w264725] with z w922698 hz2
    simp only [w977985.w130615] at hz2
    simp only [hz2]
    exact w922698
  have w441061 : RingHom.ker ρ' = w669031 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [w059295]
    exact w694965
  obtain ⟨e', halg, w713276, hsum⟩ := w343671 τ hτ L' i' _ hy' w799057 F' ρ' w694965 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) w441061 n (fun j => w400409 hi hρ w694965 (r j)) c hc hz'
  let _ : Algebra (w508860 hM ρ) (w508860 hM ρ') :=
    (w400409 hi hρ w694965).toAlgebra
  have hΦ : ∀ a, algebraMap (w508860 hM ρ) (w508860 hM ρ')
      (algebraMap L (w508860 hM ρ) a) =
      algebraMap L' (w508860 hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (w252273 hi hρ w694965 a)
  have htop : ∀ y : w508860 hM ρ', y ∈ IntermediateField.adjoin
      (w508860 hM ρ) (Set.range (algebraMap L' (w508860 hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : w508860 hM ρ) using 1
      exact Subtype.ext (w546188 hi hρ w694965 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := w153463 hΦ htop
  have : CharZero (w508860 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (w508860 hM ρ)).injective
  exact w031009 hΦ r e' halg w713276 hsum

theorem w323718 : w449063 := by
  intro w552858 w960237 g
  obtain ⟨M₁, hM₁, w343671⟩ := w552858 g
  obtain ⟨M₂, hM₂, w882424⟩ := w960237 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := w010787 L i (M ^ 2)
  obtain ⟨F', _, _, ρ', w694965⟩ := w296009 L' i' τ M
    (w586192 w570532 g M L' i' τ hτ)
  exact w356551 hM (w343671 M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (w882424 M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ w694965 r c hc hz

end w439130.w611278
