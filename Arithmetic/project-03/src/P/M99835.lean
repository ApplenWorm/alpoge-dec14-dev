import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w304662

open Polynomial

variable (M : v827334)

theorem v504438 (B : Subalgebra M.O M.K) (f : M.K) :
    f ∈ Algebra.adjoin M.F (B : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ B := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
    | algebraMap r =>
      obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective M.O r
      refine ⟨y, nonZeroDivisors.ne_zero hy, ?_⟩
      have hy' : algebraMap M.O M.F y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
      have : y • algebraMap M.F M.K (algebraMap M.O M.F x / algebraMap M.O M.F y) =
          algebraMap M.O M.K x := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K y,
          IsScalarTower.algebraMap_apply M.O M.F M.K x, ← map_mul, mul_div_cancel₀ _ hy']
      rw [this]
      exact B.algebraMap_mem x
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
        simp only [Algebra.smul_def, map_mul]; ring
      rw [this]
      exact add_mem (B.smul_mem hax b) (B.smul_mem hby a)
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x * y) = (a • x) * (b • y) := by
        simp only [Algebra.smul_def, map_mul]; ring
      rw [this]
      exact mul_mem hax hby
  · rintro ⟨a, ha, hf⟩
    have ha' : algebraMap M.O M.F a ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
    have : f = algebraMap M.F M.K (algebraMap M.O M.F a)⁻¹ * (a • f) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K a, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ha', map_one, one_mul]
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin hf)

def v045441 (B : Subalgebra M.O M.K) : B →+* Algebra.adjoin M.F (B : Set M.K) where
  toFun b := ⟨b.1, Algebra.subset_adjoin b.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem v903289 (B : Subalgebra M.O M.K) :
    letI := (v045441 M B).toAlgebra
    IsLocalization ((nonZeroDivisors M.O).map (algebraMap M.O B))
      (Algebra.adjoin M.F (B : Set M.K)) := by
  let _ := (v045441 M B).toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, a, ha, rfl⟩
    have ha' : algebraMap M.O M.F a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
    refine IsUnit.of_mul_eq_one (algebraMap M.F _ (algebraMap M.O M.F a)⁻¹) ?_
    apply Subtype.ext
    change algebraMap M.O M.K a * algebraMap M.F M.K (algebraMap M.O M.F a)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K a, ← map_mul, mul_inv_cancel₀ ha', map_one]
  · intro f
    obtain ⟨a, ha, hf⟩ := (v504438 M B f).1 f.2
    refine ⟨(⟨_, hf⟩, ⟨algebraMap M.O B a, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩), ?_⟩
    apply Subtype.ext
    change f.1 * algebraMap M.O M.K a = a • f.1
    rw [Algebra.smul_def, mul_comm]
  · intro x y h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    have : x = y := Subtype.ext h'
    rw [this]

end w304662

theorem w304662 : w681808 := by
  rintro hN hE M ⟨B, z⟩ hc
  obtain ⟨w762077, hz, het⟩ := M.atlas.w667821 _ hc
  have hT : Transcendental M.O z := (hN M.O M.K B z (M.atlas.w667821 _ hc)).2.2.2
  have w736504 : Transcendental M.F z := fun h => hT ((IsFractionRing.isAlgebraic_iff M.O M.F M.K).2 h)
  let _ := (w304662.v045441 M B).toAlgebra
  let _ := Polynomial.algebra M.O M.F
  have _ := w304662.v903289 M B
  have : IsLocalization ((nonZeroDivisors M.O).map (Polynomial.C : M.O →+* (Polynomial M.O)))
      (Polynomial M.F) :=
    Polynomial.isLocalization _ _
  let f := (Polynomial.aeval (⟨z, hz⟩ : B) : (Polynomial M.O) →ₐ[M.O] B).toRingHom
  have : IsLocalization (((nonZeroDivisors M.O).map Polynomial.C).map f)
      (Algebra.adjoin M.F (B : Set M.K)) := by
    have : ((nonZeroDivisors M.O).map Polynomial.C).map f =
        (nonZeroDivisors M.O).map (algebraMap M.O B) := by
      ext x
      simp only [Submonoid.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by simp [f]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, by simp [f]⟩
    rw [this]
    infer_instance
  have h1 := RingHom.Etale.isStableUnderBaseChange.localizationPreserves f
    ((nonZeroDivisors M.O).map Polynomial.C) (Polynomial M.F) (Algebra.adjoin M.F (B : Set M.K)) het
  let w470140 : Algebra.adjoin M.F (B : Set M.K) := ⟨z, Algebra.subset_adjoin hz⟩
  have h2 : (IsLocalization.map (Algebra.adjoin M.F (B : Set M.K)) f
      (Submonoid.le_comap_map ((nonZeroDivisors M.O).map Polynomial.C)) :
      (Polynomial M.F) →+* Algebra.adjoin M.F (B : Set M.K)) =
      (Polynomial.aeval w470140 :
        (Polynomial M.F) →ₐ[M.F] Algebra.adjoin M.F (B : Set M.K)).toRingHom := by
    apply IsLocalization.ringHom_ext ((nonZeroDivisors M.O).map Polynomial.C)
    rw [IsLocalization.map_comp]
    apply Polynomial.ringHom_ext
    · intro a
      apply Subtype.ext
      simp [f, Polynomial.algebraMap_def]
      exact IsScalarTower.algebraMap_apply M.O M.F M.K a
    · apply Subtype.ext
      simp [f, Polynomial.algebraMap_def]
      rfl
  rw [h2] at h1
  have w334294 : IsFractionRing (Algebra.adjoin M.F (B : Set M.K)) M.K := by
    refine IsFractionRing.of_field _ M.K fun w => ?_
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective B w
    exact ⟨⟨x.1, Algebra.subset_adjoin x.2⟩, ⟨y.1, Algebra.subset_adjoin y.2⟩, rfl⟩
  obtain ⟨w776756, w143018, -, -⟩ := hE M.F (Algebra.adjoin M.F (B : Set M.K)) M.K w470140
    (Algebra.adjoin M.F (B : Set M.K)).val h1 w736504 (by rw [Subalgebra.range_val]; exact w334294)
  rw [Subalgebra.range_val] at w776756
  exact ⟨w776756, w143018, w304662.v504438 M B⟩

end w439130.w285463
