module

public import P.M44535

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace w357961.w898840
open v747052 w322504
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem w693740 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def w451606 (M : v747052.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), w925072 b S X

theorem w925072.w295041 {M : v747052.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : w925072 b S X) :
    w451606 M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : w322504.{u} K} [Fintype ι] [Fintype κ]

theorem v598649 {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem w806414 {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : w925072 b S X)
    (hY : w925072 c S Y) : (Fintype.card m : ℝ) * w553964 X = Fintype.card n * w553964 Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, w512847, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases w512847.v291865 hZ'
  refine mul_left_cancel₀ (v598649 d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem w188710 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), w925072 b S X → w553964 X = Fintype.card n * r := by
  by_cases hS : w451606 M.tov747052 S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨w553964 X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (v598649 b₁).ne']
    linear_combination -w806414 h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.w295041).elim⟩

def v725453 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (w188710 S).choose

theorem w925072.w825228 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : w925072 b S X) :
    w553964 X = Fintype.card n * v725453 S :=
  (w188710 S).choose_spec F n b X h

private theorem w145036 {M : v747052.{u} K} : w451606 M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (w925072.v906890 (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).w295041

variable [Algebra.IsAlgebraic K K']

theorem w181075 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : w451606 M.tov747052 S) (hT : w451606 M.tov747052 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      w925072 b S X ∧ w925072 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := w693740 t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem w975334 {M : v747052.{u} K} (A : M.Sub ι) : w451606 M (w910061 K' A.1) :=
  (w925072.w910061 (Module.finBasis K (⊥ : IntermediateField K K')) A).w295041

theorem w916206 (M : w322504.{u} K) : w520108 K' (K' ⊗[K] M.W) fun _ => {S | w451606 M.tov747052 S} where
  bot_mem _ := w145036
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := w181075 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.v467638 hY).w295041
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := w181075 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.v479243 hY).w295041
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := w181075 (M := M) hA w145036 t
    exact (hX.map s).w295041
  w570603 t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := w181075 (M := M) w145036 hB t
    exact (hY.v663963 s).w295041

variable (K') in
def w652391 (M : w322504.{u} K) : v747052.{u} K' :=
  v747052.v376620 (K' ⊗[K] M.W) (fun _ => {S | w451606 M.tov747052 S}) (w916206 M)

theorem w251532 {S T : (w652391 K' M).Sub ι} (h : S ≤ T) : v725453 (M := M) S.1 ≤ v725453 (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := w181075 (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := w367611.monotone ((hX.v171196 hY).mp h)
  rw [hX.w825228, hY.w825228] at h'
  exact le_of_mul_le_mul_left h' (v598649 b)

theorem w710501 (t : Matrix κ ι K') (S : (w652391 K' M).Sub ι) (T : (w652391 K' M).Sub κ) :
    v725453 (M := M) (S.map t ⊔ T).1 - v725453 (M := M) T.1 =
      v725453 (M := M) S.1 - v725453 (M := M) (S ⊓ T.v663963 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := w181075 (M := M) S.2 T.2 t
  have e₁ : w553964 (M := M) (X.map (w506487 b s) ⊔ Y) =
      Fintype.card n * v725453 (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).v479243 hY).w825228
  have e₄ : w553964 (M := M) (X ⊓ Y.v663963 (w506487 b s)) =
      Fintype.card n * v725453 (M := M) (S ⊓ T.v663963 (s.map (algebraMap F K'))).1 :=
    (hX.v467638 (hY.v663963 s)).w825228
  have key := congrArg ENNReal.toReal (M.rel_map (w506487 b s) X Y)
  rw [w377411, w377411] at key
  simp only [w919496.rel, w230914,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (w506487 b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (v598649 b).ne' ?_
  linear_combination -e₁ + hY.w825228 + hX.w825228 - e₄ + key

theorem w608423 (M : w322504.{u} K) : w433160 (w652391 K' M)
    fun S T => ENNReal.ofReal (v725453 (M := M) S.1 - v725453 (M := M) (S ⊓ T).1) where
  w644840 h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  w961613 A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (w251532 hBA)) (sub_nonneg.mpr (w251532 hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [w710501]

variable (K') in
def w078251 (M : w322504.{u} K) : w924590.{u} K' :=
  w924590.v376620 (w652391 K' M) (fun S T => ENNReal.ofReal (v725453 (M := M) S.1 - v725453 (M := M) (S ⊓ T).1))
    (w608423 M)

variable (K') in
def w618575 (M : w322504.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((w078251 K' M).tov747052.Sub ι) where
  toFun A := ⟨w910061 K' A.1, w975334 A⟩
  map_sup' A B := Subtype.ext (w447120 A B)
  map_inf' A B := Subtype.ext (w519323 A B)
  map_top' := Subtype.ext w785714
  map_bot' := Subtype.ext w342484

theorem w963152 (t : Matrix κ ι K) (A : M.Sub ι) :
    w618575 K' M κ (A.map t) = (w618575 K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (w013232 t A)

theorem w399671 (t : Matrix κ ι K) (B : M.Sub κ) :
    w618575 K' M ι (B.v663963 t) = (w618575 K' M κ B).v663963 (t.map (algebraMap K K')) :=
  Subtype.ext (w008235 t B)

theorem w207629 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (w078251 K' M).tov747052.Sub ι} {X : M.Sub (ι × n)} (h : w925072 b S.1 X) :
    Fintype.card n * ((w078251 K' M).rel S ⊥).toReal = w553964 X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (w925072.v906890 (M := M.tov747052) (ι := ι) (K' := K') d).w825228
  rw [w629957, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (v598649 d).ne'
  change _ * (ENNReal.ofReal (_ - v725453 (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.w825228, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (w251532 bot_le))

theorem w793853 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((w078251 K' M).rel ((w618575 K' M ι A).map (t.map F.val)) ⊥).toReal =
      w553964 (M := M) ((Sub.v361912 fun _ : n => A).map (w506487 b t)) :=
  w207629 ((w925072.w910061 b A).map t)

theorem w768316 (A : M.Sub ι) : ((w078251 K' M).rel (w618575 K' M ι A) ⊥).toReal = w553964 A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := w207629 (S := w618575 K' M ι A) (w925072.w910061 b A)
  rw [w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (v598649 b).ne' h

theorem w119766 (S : (w078251 K' M).tov747052.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (w618575 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : w451606 M.tov747052 S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (w239487 b ι).map (algebraMap F K'), Subtype.ext h.w352397⟩

theorem w306537 (S T : (w078251 K' M).tov747052.Sub ι) : (w078251 K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end w357961.w898840
