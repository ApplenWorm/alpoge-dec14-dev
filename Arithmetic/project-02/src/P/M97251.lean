module
public import P.M10931
public import P.M04317

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def v566686 : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.v288850 v.embedding (v272779 j)

variable (η v B) in
def v232916 (u : K) : ℝ := ⨆ φ : η.v566686 v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem w507308 {φ : K →+* ℂ} (hφ : φ ∈ η.v566686 v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = v272779 j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem v068134 {φ : K →+* ℂ} (hφ : φ ∈ η.v566686 v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (w507308 hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem w104129 {j : ℕ} (hj : j ≤ B) : η.v288850 v.embedding (v272779 j) ⊆ η.v566686 v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem w239090 {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem w803589 (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem w099087 : (η.v566686 v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := w583441 η v.embedding (w113974 j)
  exact hφ ▸ Set.finite_range φ

theorem w661257 : (η.v566686 v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := w583441 η v.embedding (w113974 0)
  have : Nonempty (Fin η.v838020) := ⟨⟨0, η.v065462⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (w104129 (Nat.zero_le B))

theorem w064749 {φ : K →+* ℂ} (hφ : φ ∈ η.v566686 v B) (u : K) : ‖φ u‖ ≤ η.v232916 v B u := by
  have := (w099087 (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.v566686 v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem w672627 (u : K) : ∃ φ ∈ η.v566686 v B, η.v232916 v B u = ‖φ u‖ := by
  have := (w099087 (η := η) (v := v) (B := B)).to_subtype
  have := (w661257 (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.v566686 v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem v468008 (u : K) : 0 ≤ η.v232916 v B u := by
  obtain ⟨φ, -, h⟩ := η.w672627 (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem w784321 (u w : K) : η.v232916 v B (u + w) ≤ η.v232916 v B u + η.v232916 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.w672627 (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (w064749 hφ u) (w064749 hφ w))

omit [NumberField F] in
theorem w226007 (c : F) (u : K) : η.v232916 v B (c • u) = v c * η.v232916 v B u := by
  have h : ∀ φ : η.v566686 v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, v068134 φ.2]
  simp only [v232916, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem w707135 (u w : K) : η.v232916 v B (u * w) ≤ η.v232916 v B u * η.v232916 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.w672627 (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (w064749 hφ u) (w064749 hφ w) (norm_nonneg _) (v468008 u)

theorem w135113 {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.v232916 v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.v232916 v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.w672627 (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w707135 _ _).trans (mul_le_mul_of_nonneg_left ih (v468008 _))

theorem w459205 (u : K) (j : ℕ) : η.v232916 v B (u ^ j) = η.v232916 v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.w672627 (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (w064749 hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.w672627 (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact w064749 hφ _

theorem w797240 {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.v232916 v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.w672627 (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := w507308 hφ
  rw [he, w239090 hσ hT]
  exact w913900 ((natDegree_map_le).trans hQ) (fun i ↦ (w803589 Q i).trans_le (h i)) j

theorem v702672.w519565 {u : K} (hu : η.v702672 B u) (i : ℕ) :
    v ((η.w021049 u).coeff i) ≤ w283597 B * η.v838020 * η.v232916 v B u := by
  rw [mul_assoc, ← w803589]
  refine w990185 ((natDegree_map_le).trans hu.w336522) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := w583441 η v.embedding (w113974 j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.v838020, η.v232916 v B u :=
        Finset.sum_le_sum fun a _ ↦ w064749 (w104129 hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.v838020 * η.v232916 v B u := by simp

theorem v702672.w525011 {D : ℕ} {u : K} (hu : η.v702672 D u) (hD : η.v838020 * D ≤ B) (i j : ℕ) :
    v (((η.v167555 u).coeff j).coeff i) ≤
      w283597 B * 2 ^ η.v838020 * max 1 (η.v232916 v B u) ^ η.v838020 := by
  rw [mul_assoc, ← w803589]
  have w795580 : (((η.v167555 u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.w470994 j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine w990185 w795580 (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := w583441 η v.embedding (w113974 k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.v232916 v B u) := fun a ↦
    (w064749 (w104129 hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (w365340 _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end w439130.w250134
