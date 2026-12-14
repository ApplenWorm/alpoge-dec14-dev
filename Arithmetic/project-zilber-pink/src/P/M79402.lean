import P.M58032

set_option autoImplicit false
noncomputable section
namespace w228282.w939296.T
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem w128584 (A B : v460876 G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w220188 : toC (1 : v460876 G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w231131 (A B : v460876 G ℤ) : v886128 (A * B) = v886128 A * v886128 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w545080 : v886128 (1 : v460876 G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem v834731 (T : w300491 G) : w913766 1 T = T := by
  rw [w913766, show (1 : v460876 G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from w220188.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem v037707 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem w040872 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem w903156 {K : Type} [Field K] {s : Set (v460876 G K)} {U : Submodule K (v460876 G K)} (a b : v460876 G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : v460876 G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem w484057 {𝔩 w431854 : Lie G} {a b : v460876 G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ w431854) {X : v460876 G ℂ} (hX : X ∈ v015092 𝔩) :
    toC a * X * toC b ∈ v015092 w431854 := w903156 _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [w128584, w128584]⟩) hX

theorem w537616 {α : v460876 (g + r) ℚ} (h : v879467 α) : v879467 α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem w270263 {α A : v460876 (g + r) ℚ} (h : v879467 α) (hA : w155687 A) : w155687 (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := w537616 h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have w911673 : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have w376869 := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at w376869
  rw [w238469, transpose_mul, transpose_mul, mul_assoc, mul_assoc, w911673, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← w376869]
  simp only [mul_assoc]

theorem v745273 {A : v460876 G ℂ} (h : A.det ≠ 0) (B : Matrix (w613553 G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem w392229 {T T' : w300491 (g + r)} (h : (w676138 T).det ≠ 0) (h' : (w676138 T').det ≠ 0) {a : v460876 (g + r) ℂ}
    (H : w779923 T' * a = a * w779923 T) : ∃ Y : w300491 (g + r), a * w073643 T = w073643 T' * Y := by
  have h1 : ∀ T : w300491 (g + r), w073643 T = w676138 T * fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)) := fun T => by
    rw [w676138, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : w779923 T * w073643 T = I • w073643 T := by
    rw [w779923, h1, Matrix.mul_assoc, (v745273 h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ, a * w073643 T = w676138 T' * Y := ⟨_, (v745273 h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * w073643 T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, w779923, Matrix.mul_assoc, (v745273 h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (v745273 h' (I • Y)).1, ← this, (v745273 h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem w914503 {T T' : w300491 (g + r)} (h : (w676138 T).det ≠ 0) (h' : (w676138 T').det ≠ 0) {a b : v460876 (g + r) ℚ} (w085426 : a * b = 1)
    (H : w779923 T' * toC a = toC a * w779923 T) (H' : w779923 T * toC b = toC b * w779923 T') {𝔩 w431854 : Lie (g + r)}
    (hl : ∀ A ∈ w431854, b * A * a ∈ 𝔩) : w457948 w431854 T' ≤ w457948 𝔩 T := by
  obtain ⟨Y, hY⟩ := w392229 h h' H
  obtain ⟨Y', hY'⟩ := w392229 h' h H'
  obtain ⟨k, hk⟩ : ∃ k : w300491 (g + r), w805591 T' * toC a = k * w805591 T := by
    have h1 : w805591 T' * toC a * w073643 T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, w805591, w073643, fromCols_mul_fromRows]; simp
    generalize w805591 T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, w073643, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [w805591, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (w805591 T * toC (b * A * a) * w073643 T) * Y' = w805591 T' * toC A * w073643 T'
  conv_rhs => rw [← v037707 w085426 A, w128584, w128584, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem w240849 (h5 : w008834) {T T' : w300491 (g + r)} (hT : T' ∈ w982834 g r) {a b : v460876 (g + r) ℚ} (w085426 : a * b = 1)
    (w925231 : b * a = 1) (H : w779923 T = toC b * w779923 T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ v482476 g 𝔲, a * A * b = A) :
    ∀ A ∈ w240665 𝔲 T, a * A * b ∈ w240665 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (w240665 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ w240665 𝔲 T') (hB : a * B * b ∈ w240665 𝔲 T') => by
        have := (w240665 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, w040872 w925231, w040872 w925231, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : w240665 𝔲 T ≤ 𝔨)
  · show w779923 T ∈ v015092 𝔨
    rw [H]
    refine w484057 (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ w240665 𝔲 T'
    rw [v037707 w085426]
    exact (le_sup_left : v804134 T' ≤ _) hA
  · show a * A * b ∈ w240665 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : v482476 g 𝔲 ≤ _) hA

theorem w257975 (h1 : w819929) (h2 : w867821) (h4 : w781981) (h5 : w008834) : w573018 := by
  intro g r α hα
  obtain ⟨hβ, w085426, w925231⟩ := w537616 hα
  have w230757 : toC α * toC α⁻¹ = 1 := by rw [← w128584, w085426, w220188]
  have w057469 : toC α⁻¹ * toC α = 1 := by rw [← w128584, w925231, w220188]
  have hg : ∀ T ∈ w982834 g r, w913766 α T ∈ w982834 g r ∧ w779923 (w913766 α T) = toC α * w779923 T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv w230757]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have w298783 := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at w298783
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ v482476 g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [w298783 0 0 0 S (by simp [w238469]), mul_assoc, w085426, mul_one]
    simp [w601501]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ v482476 g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, v037707 w925231]
  have hp : ∀ A, w155687 A → w769232 (α * A * α⁻¹) = γ * w769232 A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [w298783 _ a v S a3, mul_assoc, w085426, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have w391106 : ∀ 𝔩 w431854 : Lie (g + r), w773707 α 𝔩 w431854 ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ w431854) ∧ ∀ A ∈ w431854, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 w431854 => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((v037707 w085426 A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => v037707 w925231 A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (w391106 _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (w391106 _ _).2 ⟨w240849 h5 (hg T hT).1 w085426 w925231 (by rw [(hg T hT).2, v037707 w057469]) (hu 𝔲),
      w240849 h5 hT w925231 w085426 (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 w431854 hc => ?_⟩
  obtain ⟨c1, c2⟩ := (w391106 _ _).1 hc
  have par : (∀ A ∈ 𝔩, w155687 A) → ∀ A ∈ w431854, w155687 A := fun h A hA => v037707 w085426 A ▸ w270263 hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ w484057 c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : w419489 δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, v886128, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have w485701 : v886128 δ⁻¹.1 = (v886128 δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← w231131, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, w545080])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← v037707 w085426 A]
    refine w903156 _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, w231131, w231131, w485701, a3, ← mul_assoc,
      mul_assoc (v886128 δ'.1) _ (_ * _), mul_assoc (v886128 δ'.1) (_ * _), v037707 w925231]
  · rw [hp A (hP A hA.1)]
    refine w903156 _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [w040872 w925231, w040872 w925231, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := w484057 c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← w040872 w057469, ← w040872 w057469, ← (hg T hT).2, ← w128584, ← w128584, v037707 w085426] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact w484057 c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, w085426, v834731]⟩
    have := w484057 c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, v037707 w057469, ← inv_eq_right_inv w057469, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : w779923 (w913766 α T) * toC α = toC α * w779923 T := by rw [(hg T hT).2, mul_assoc, w057469, mul_one]
    have w560602 : w779923 T * toC α⁻¹ = toC α⁻¹ * w779923 (w913766 α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, w057469, one_mul]
    exact le_antisymm (w914503 a1 a2 w085426 a3 w560602 c2) (w914503 a2 a1 w925231 w560602 a3 c1)

end w228282.w939296.T
