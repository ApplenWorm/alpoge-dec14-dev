module
public import P.M73715

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w204743

open Matrix

namespace w998396

variable {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ]

theorem w486278 {W : Set (τ → F)} (hW : Submodule.span F W = ⊤) (t₀ : τ) {u : τ → F}
    (hu : u ≠ 0) : ∃ c : τ → τ → F, c t₀ = u ∧ (∀ t, t ≠ t₀ → c t ∈ W) ∧
      (Matrix.of fun s t => c t s).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, w108786, w802162, hli⟩ := exists_linearIndepOn_id_extension (K := F)
    (s := {u}) (t := insert u W) ((linearIndepOn_singleton_iff F (v := (id : (τ → F) → τ → F))).2 hu) (by simp)
  have w382661 : LinearIndependent F ((↑) : b → τ → F) := hli
  have w217862 : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → τ → F)) := by
    rw [Subtype.range_coe, ← hW]
    exact Submodule.span_le.2 fun w hw => w802162 (Set.mem_insert_of_mem _ hw)
  let e := (Pi.basisFun F τ).indexEquiv (Module.Basis.mk w382661 w217862)
  let ub : b := ⟨u, w108786 (Set.mem_singleton u)⟩
  let e' := e.trans (Equiv.swap (e t₀) ub)
  have w681963 : e' t₀ = ub := by simp [e']
  refine ⟨fun t => (e' t : τ → F), by simp [w681963, ub], fun t ht => ?_, ?_⟩
  · have w713276 : e' t ≠ ub := fun h => ht (e'.injective (h.trans w681963.symm))
    rcases hbt (e' t).2 with h | h
    · exact absurd (Subtype.ext h) w713276
    · exact h
  · have hc : (Matrix.of fun s t => (e' t : τ → F) s).col = fun t => (e' t : τ → F) := by
      ext t s; rfl
    have hunit : IsUnit (Matrix.of fun s t => (e' t : τ → F) s) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hc]; exact w382661.comp e' e'.injective)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem w879878 (A : Matrix τ τ F) (t₀ : τ) (v : τ → F) :
    (A.updateCol t₀ v).det = ∑ s, v s * cramer A (fun j => if s = j then 1 else 0) t₀ := by
  rw [← cramer_apply, LinearMap.pi_apply_eq_sum_univ (cramer A) v, Finset.sum_apply]
  simp [smul_eq_mul]

theorem w161804 {P : Type} [Nonempty P] (w : P → τ → F)
    (hw : Submodule.span F (Set.range w) = ⊤) (t₀ : τ) :
    Submodule.span F (Set.range fun X : τ → P => fun s =>
      cramer (Matrix.of fun s t => w (X t) s) (fun j => if s = j then 1 else 0) t₀) = ⊤ := by
  by_contra w713276
  obtain ⟨f, w029106, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
  let u : τ → F := fun s => f (fun j => if s = j then 1 else 0)
  have hu : u ≠ 0 := by
    intro hu0
    apply w029106
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show f (fun j => if s = j then 1 else 0) = u s from rfl, hu0, Pi.zero_apply, smul_zero]
  obtain ⟨c, hc₀, w673740, w557112⟩ := w486278 hw t₀ hu
  have w713643 : ∀ t, t ≠ t₀ → ∃ y, w y = c t := w673740
  choose! X hX using w713643
  have hA : (Matrix.of fun s t => w (X t) s).updateCol t₀ u = Matrix.of fun s t => c t s := by
    ext s t
    by_cases ht : t = t₀
    · rw [ht]; simp [updateCol_apply, hc₀]
    · simp [updateCol_apply, ht, hX t ht]
  have w579418 := hle (Submodule.subset_span ⟨X, rfl⟩)
  rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at w579418
  apply w557112
  rw [← hA, w879878]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans w579418
  rw [smul_eq_mul]
  exact mul_comm _ _

end w998396

open w998396 in
public theorem w799893 : w998396 := by
  intro F τ _ _ _ g k B h t₀ w477261 t
  let A : (τ → (Fin g → F) × (Fin g → F)) → Matrix τ τ F :=
    fun X => Matrix.of fun s t => (X t).1 ⬝ᵥ B s *ᵥ (X t).2
  let ℓ : (τ → (Fin g → F) × (Fin g → F)) → τ → F :=
    fun X s => cramer (A X) (fun j => if s = j then 1 else 0) t₀
  let G : τ → Matrix (Fin k) (Fin k) F := fun s => Matrix.of fun i i' => h i ⬝ᵥ B s *ᵥ h i'
  let Φ : (τ → F) →ₗ[F] Matrix (Fin k) (Fin k) F := Fintype.linearCombination F G
  have key : ∀ X : τ → (Fin g → F) × (Fin g → F), (Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det) =
        Φ (ℓ X) := by
    intro X
    ext i i'
    have hu : (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2) =
        (A X).updateCol t₀ (fun s => h i ⬝ᵥ B s *ᵥ h i') := by
      ext s t'; simp [A, updateCol_apply]
    rw [Matrix.of_apply, hu, w879878]
    simp [Φ, Fintype.linearCombination_apply, Matrix.sum_apply, G, ℓ, mul_comm]
  have hG : G t = Φ (fun j => if t = j then 1 else 0) := by
    change G t = ∑ x, (if t = x then (1 : F) else 0) • G x
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_smul])
      (fun h => absurd (Finset.mem_univ t) h), if_pos rfl, one_smul]
  have hℓ : Submodule.span F (Set.range ℓ) = ⊤ :=
    w161804 (fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) w477261 t₀
  simp_rw [key]
  rw [show Set.range (fun X => Φ (ℓ X)) = Φ '' Set.range ℓ from Set.range_comp Φ ℓ,
    ← Submodule.map_span, hℓ]
  rw [show (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') = G t from rfl, hG]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end w439130.w611278.w960669.w204743
