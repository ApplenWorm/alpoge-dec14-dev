import P.M53953
import P.M13607
import P.M60071

noncomputable section

namespace w439130.v917244

open w351061 NumberField Height MvPolynomial Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828
open w439130.V.w564828.v879065 w439130.V.w214750
open Fintype (card)

namespace w885330

open w439130.v262029.w374723.Field.v386368.w371261 (w903527 w013045)

theorem w958835 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    w536890 e (t ∘ π) ↔ w536890 e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      w903527 π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      w903527 π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem w446235 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    w854558 e (t ∘ π) x ↔ w854558 e t x :=
  ⟨w013045 π.symm (fun p => by simp), w013045 π fun _ => rfl⟩

theorem w592472 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : w854558 g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem w200843 {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : w289150) {g : ℕ}

theorem w169139 (hS : X.v074912 g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact w592472 hS.indep (hS.size.1 k)
    | inr l => exact w592472 hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (w200843 ha)

theorem w331126 (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (v724479 X) := by
  have h2 : IsTranscendenceBasis ℚ (v724479 X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem w410164 (hS : X.v074912 g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem v685085 (hS : X.v074912 g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem w894004 (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem w744220 {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (w637352 : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', w637352] using this

theorem w575918 (hS : X.v074912 g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem w192979 (hS : X.v074912 g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (v724479 X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : v724479 X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [v724479, w289150.y]
    rw [hc, X.vertical a _ (w575918 X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : v724479 X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [v724479, w289150.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def w766247 : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem w698518 (A : w571033 X) : A.w667821.y = X.y ∘ w766247 X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [w766247, coord, w289150.y]

theorem w026259 (hS : X.v074912 g) (p : Fin X.m ⊕ Fin X.s) : w854558 g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem w973750 (A : w571033 X) (hS : X.v074912 g) : A.w667821.v074912 (2 * g) := by
  have hy : ∀ p, A.w667821.y p = X.y (w766247 X p) := fun p => congrFun (w698518 X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [w698518 X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact w013045 _ hy (w439130.v262029.w374723.w374404.w968506 (hS.size.1 k) hle)
    · exact w013045 _ hy (w439130.v262029.w374723.w374404.w968506 (hS.size.2.1 l) hle)
  · exact w013045 _ hy
      (w439130.v262029.w374723.w374404.w968506 (w026259 X hS (finSumFinEquiv.symm i)) hle)

end w885330

open w885330 in
theorem w920297 : w793520 := by
  intro w510880 _ vert X g hS
  have hT := w169139 X hS
  have hB := w331126 X hT
  obtain ⟨D, w225853, w637352⟩ := w510880 X.K ⊥ (X.m + X.s) (v724479 X) hB
  have w376592 : w850248.w101243 ⊥ D (v724479 X) := ⟨fun i => w225853 i, w637352⟩
  have w354342 : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (v724479 X j) • D j :=
    fun E => vert X.K ⊥ _ (v724479 X) D hB w376592 E fun x hx => w894004 X E hx
  let w107538 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (w744220 X w637352) fun E _ => by
      rw [w354342 E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have w197245 : ∀ i, w107538 i = D i := fun i => Basis.mk_apply _ _ _
  have w363338 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [w354342 (X.D a)]
    simp only [w192979 X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : w571033 X := ⟨w107538, hB, w410164 X hS, v685085 X hS, fun i j => by rw [w197245]; exact w637352 i j,
    fun a => by rw [w197245]; exact w363338 a⟩
  refine ⟨A, w973750 X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.w667821.y = (φ ∘ X.y) ∘ w766247 X := by rw [w698518 X A]; rfl
  rw [hc]
  exact ⟨w958835 _ _, w446235 _ _⟩

end w439130.v917244
