import P.M94060
import P.M03869
import P.M29592

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem v759039 (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem w848921 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [v759039 _ hb, v759039 _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem w972342 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, w848921]

theorem w745978 (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (w848921 V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem w672283 (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ w502884 s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem w738408 {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem w863214 {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : w877358 Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem w530153 [w030724 Ω F] (hC : w325526) (y : w877358 Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.v494659 (y.v121985 b) a := by
  rw [v759039 _ hb, hC.w130204]
  by_cases ha : a = 0
  · simp [ha, w877358.v494659]
  · rw [y.w428718 ha, y.w428718 (div_ne_zero ha hb), y.w620740 hC.w633397 ha hb, sub_nonneg]

theorem w200391 {b : w267866 L t} {V : ValuationSubring F} (h : w165908 b.1 V) : Over L Ω V :=
  fun c => h _ (b.v179990 c)

theorem w633383 {p q : w267866 L t → Prop} (h : w181039 p) (hpq : ∀ b, p b → q b) : w181039 q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem w415629 (w544947 : w476863 L t) {ι : Type} (s : Finset ι) {p : ι → w267866 L t → Prop}
    (h : ∀ i ∈ s, w181039 (p i)) : w181039 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact w633383 (w544947.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem w441816 (w544947 : w476863 L t) (s : Finset Ω) :
    w181039 fun b : w267866 L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  w415629 w544947 s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem w386809 (k : w032377) (h : v696127 L t) {p : w267866 L t → Prop} (hp : w181039 p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.w453110 h).finite v752461.v906890 p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.w453110 h).w683356 v752461.v906890
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.w482450.w807625 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def v388482 {N N' : v752461 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem w409377 {N N' : v752461 L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : v388482 h γ a = γ a := rfl

theorem w247468 (w544947 : w476863 L t) {ι : Type} (s : Finset ι) (N : ι → v752461 L t) (N₀ : v752461 L t)
    (A : Finset Ω) : ∃ N' : v752461 L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : v752461 L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := w544947.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def w731036 {ρ : ℕ} (κ : Fin ρ → Ω) : w467740 F ρ →ₗ[F] F × F where
  toFun := w687699 κ
  map_add' g g' := by simp [w687699, Finset.sum_add_distrib]
  map_smul' c g := by simp [w687699, Finset.mul_sum]

theorem w584171 {ρ : ℕ} (κ : Fin ρ → Ω) (g : w467740 F ρ) : w731036 κ g = w687699 κ g := rfl

end w439130.w893729.v024315
