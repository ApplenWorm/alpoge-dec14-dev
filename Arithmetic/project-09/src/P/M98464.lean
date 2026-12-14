module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem w024565.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : w024565 O K₀ K₁) (h₁₂ : w024565 O K₁ K₂)
    (hle : K₀ ≤ K₁) : w024565 O K₀ K₂ := by
  intro Ξ w943557
  obtain ⟨w962642, w144456, h₁⟩ := h₁₂ Ξ w943557
  obtain ⟨w457383, w929725, h₀⟩ := h₀₁ w962642 w144456
  refine ⟨w457383, w929725, fun strict D hD => ?_⟩
  obtain ⟨D₁, w731726, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, w027689, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (w027689 x (hle hx)).trans (w731726 x hx), hb₂⟩

def w685470 (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem w544211 {K : IntermediateField ℚ M} {x : M} : x ∈ w685470 K ↔ IsAlgebraic K x := by
  rw [w685470, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem w208048 (K : IntermediateField ℚ M) : K ≤ w685470 K := fun x hx =>
  w544211.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem w153390 [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (w685470 K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem w181091 [IsAlgClosed M] (alg : w089210) (w005080 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : w024565 O K (w685470 K) := by
  classical
  intro Ξ w943557
  choose! w457383 w929725 h using fun x (hx : x ∈ Ξ) => alg M O w005080 K x (w544211.1 (w943557 x hx))
  refine ⟨Ξ.biUnion w457383, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact w929725 x hx g hg

theorem w292448 : w347219 := by
  intro alg simple M _ _ _ O w005080 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ w024565 O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨w685470 K₀, w208048 K₀, w153390 K₀, by simp,
        w181091 alg w005080 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, w855606⟩ := ih
      have w734074 : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨w685470 (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (w734074.trans (w208048 _)), w153390 _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact w208048 _ hx
        · exact w208048 _ (w734074 (hs y hy))
      · exact (w855606.trans (simple M O L hL x) hKL).trans (w181091 alg w005080 _) (hKL.trans w734074)
  intro Ξ _
  obtain ⟨L, -, -, hs, w855606⟩ := key Ξ
  exact w855606 Ξ hs

end w439130.V.v651840
