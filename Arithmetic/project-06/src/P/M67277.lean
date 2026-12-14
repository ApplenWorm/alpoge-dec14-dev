module
public import P.M83746
public import P.M09392

@[expose] public section

noncomputable section
namespace w439130.w056610.w637777
open w351061 MvPolynomial Module w439130.V w439130.V.w618655

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem w592472 {ι : Type} {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : w854558 g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, w152520, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact w152520 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using w428092))

private theorem v837297 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hP : w260337 g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (w592472 hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E :=
    (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.w501751 ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

private theorem w268920 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

private theorem w875597 (hD : w866641) (hE : w850248.w469660) {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧
        ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, w378312⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, w268920]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [w378312]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [w268920, w378312] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have w217862 : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli w217862, fun i j => by rw [Basis.mk_apply]; exact w378312 i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

private theorem v121621 {n : ℕ} {t : Fin n → K} (w107538 b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) :
    (Matrix.of fun l j => w107538 j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => w107538.repr (b l) j) *
      Matrix.transpose (Matrix.of fun l j => w107538 j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← w268920, w107538.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

private theorem w784675 {n : ℕ} {t : Fin n → K} (w107538 b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => w107538 j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => w107538 j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (w107538 j)) (u i), w268920, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end Helpers

abbrev w064691 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) : Pair :=
  { P with w107538 := b }

theorem w974408 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : w260337 g P T) :
    ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K),
      δ ≠ 0 ∧ w798481.w360299 (w064691 P b) T ∧
        ∀ u : Fin P.n → P.K, P.w965591 u = (w064691 P b).w965591 u * δ := by
  obtain ⟨b, hbt, hb⟩ :=
    w875597 w850248.w130639 w850248.w122785 (v837297 P T hP)
  refine ⟨b, (Matrix.of fun l j => P.w107538 j ((P.x ∘ T) l)).det, v121621 P.w107538 b hbt,
    fun i j => ?_, fun u => w784675 P.w107538 b hb u⟩
  change b j (P.x (T i)) = _
  rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
  exact if_congr eq_comm rfl rfl

theorem w461297 {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (w083319 : ∀ u : Fin P.n → P.K, P.w965591 u = (w064691 P b).w965591 u * δ)
    (h : w906782 g P T m k f) : w906782 g (w064691 P b) T m k fun i => f i / δ ^ m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  change w913216 g P.x (f i / δ ^ m / (w064691 P b).w965591 (P.x ∘ T) ^ m)
  have e : f i / δ ^ m / (w064691 P b).w965591 (P.x ∘ T) ^ m =
      f i / P.w965591 (P.x ∘ T) ^ m := by
    rw [w083319 (P.x ∘ T)]
    ring
  rw [e]
  exact h3 i

theorem w539573 {g m k N : ℕ} {P : Pair} {f : Fin N → P.K}
    {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (w083319 : ∀ u : Fin P.n → P.K, P.w965591 u = (w064691 P b).w965591 u * δ)
    (h : w461013 g P m k f) : w461013 g (w064691 P b) m k fun i => f i / δ ^ m := by
  obtain ⟨t, ht, u, hu, hF⟩ := h
  refine ⟨t, ht, u, hu, fun O c hq hc => ?_⟩
  obtain ⟨I, hI, hmem, hunit⟩ := hF O c hq hc
  have w513829 := w083319 (u ∘ I)
  refine ⟨I, fun h0 => hI (by rw [w513829]; exact mul_eq_zero_of_left h0 δ), fun i => ?_, hunit⟩
  change f i / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 (u ∘ I) ^ m) ∈ O
  have e : f i / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 (u ∘ I) ^ m) =
      f i / (P.x c ^ k * P.w965591 (u ∘ I) ^ m) := by
    rw [w513829]
    ring
  rw [e]
  exact hmem i

end w439130.w056610.w637777
