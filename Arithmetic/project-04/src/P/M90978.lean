module
public import P.M30898
public import P.M72239
public import P.M37561

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w713173
open w351061 w439130.V w439130.V.w618655

theorem w240345 (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (w438600 : ∀ c, τ c ∈ S) (hτ : P.w965591 τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.w965591 u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, w329409.w461013.w586702 P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, w438600 c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.w965591 fun l => (w l : P.K))
  have w713276 : P.w965591 (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, w438600 c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, w713276, fun l a ha => ?_⟩
  have h := w329409.w461013.w687154 P (fun l => (w l : P.K)) w713276 l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have w974735 : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [w974735] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq w713276 h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem w635253 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : w798481.w360299 P T) :
    P.w965591 (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.w107538 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.w965591, h, Matrix.det_diagonal]

theorem w435990 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : w260337 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    w329409.w461013.w592472 hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.w501751 ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem v685085 (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.w501751]⟩

end w439130.v875870.w604267.w713173
