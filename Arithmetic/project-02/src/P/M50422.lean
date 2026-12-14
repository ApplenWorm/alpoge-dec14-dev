import P.M41348

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace v850939

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : v696127 Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : w032377) (hx : v696127 Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.w482450.w438562 Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem v538031 (k : w032377) (hx : v696127 Ω x) (T : Finset K) : ∃ N : v752461 Ω x, w030724 Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.w453110 hx).level v752461.v906890 T
  exact ⟨N, ((k.w453110 hx).w683356 N).1, h⟩

theorem w083519 (k : w032377) (hx : v696127 Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : v752461 Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def v121055 (N : v752461 Ω x) (h : w030724 Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def v926054 (N : v752461 Ω x) (h : w030724 Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (v121055 N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end v850939

theorem w253220 : w145673 := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨v850939.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := v850939.v538031 k hx ∅
    exact ⟨v850939.v121055 N h⟩
  · have := v850939.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := v850939.w083519 k hx C₁
  obtain ⟨T₂, h₂⟩ := v850939.w083519 k hx C₂
  obtain ⟨N, h, hN⟩ := v850939.v538031 k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨v850939.v121055 N h, v850939.v926054 N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    v850939.v926054 N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end w439130.w893729.Inter
