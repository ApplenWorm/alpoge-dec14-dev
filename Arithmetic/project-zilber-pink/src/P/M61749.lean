import Mathlib
import P.M52385

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def w729542 (f : ℝ →ₗ[ℚ] ℚ) : v460876 g ℝ →ₗ[ℚ] v460876 g ℚ := f.mapMatrix

private lemma w677527 {x : ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ x).1 h

private lemma w772072 : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero (w677527 fun f => by_contra fun hf => h ⟨f, hf⟩)
  exact ⟨(f 1)⁻¹ • f, by simp [hf]⟩

private lemma w357002 (f : ℝ →ₗ[ℚ] ℚ) (c : ℝ) (A : v460876 g ℚ) :
    w729542 f (c • toR A) = f c • A := by
  ext i j
  have : c * (A i j : ℝ) = A i j • c := by rw [Rat.smul_def, mul_comm]
  simp [w729542, toR, this, mul_comm]

private lemma w713812 {U : Submodule ℚ (v460876 g ℚ)} {Y : v460876 g ℝ}
    (hY : Y ∈ w600514 (U : Set (v460876 g ℚ))) (f : ℝ →ₗ[ℚ] ℚ) : w729542 f Y ∈ U := by
  suffices ∀ c : ℝ, w729542 f (c • Y) ∈ U by simpa using this 1
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro c
    show w729542 f (c • toR A) ∈ U
    rw [w357002]
    exact U.smul_mem _ hA
  | zero => intro c; simp
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact U.add_mem (hx c) (hy c)
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

private lemma w409984 {U : Submodule ℚ (v460876 g ℚ)} {Y : v460876 g ℝ}
    (h : ∀ f : ℝ →ₗ[ℚ] ℚ, w729542 f Y ∈ U) : Y ∈ w600514 (U : Set (v460876 g ℚ)) := by
  classical
  set b := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset _ := Finset.univ.biUnion fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
    (b.repr (Y p.1 p.2)).support
  have hY : Y = ∑ i ∈ S, b i • toR (w729542 (b.coord i) Y) := by
    ext k l
    have hsub : (b.repr (Y k l)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
        (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (k, l))
    have key := b.linearCombination_repr (Y k l)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _
      (fun i _ => zero_smul ℚ (b i))] at key
    rw [Matrix.sum_apply]
    conv_lhs => rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w729542, toR, Rat.smul_def, mul_comm]
  rw [hY]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

private lemma w143734 (f : ℝ →ₗ[ℚ] ℚ) (B : v460876 g ℚ) (Y : v460876 g ℝ) :
    f (toR B * Y).trace = (B * w729542 f Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (toR B i j) * Y j i = B i j • Y j i by simp [toR, Rat.smul_def], map_smul]
  simp [w729542, smul_eq_mul]

private lemma w504884 {k : ℕ} {v : Fin k → v460876 g ℚ} (w573381 : LinearIndependent ℚ v) :
    LinearIndependent ℝ (toR ∘ v) := by
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro c hc i
  apply w677527
  intro f
  have h := congrArg (w729542 f) hc
  simp only [Function.comp_apply, map_sum, map_zero, w357002] at h
  exact w573381 (fun j => f (c j)) h i

private lemma w806913 (s : Set (v460876 g ℚ)) :
    w600514 (Submodule.span ℚ s : Set (v460876 g ℚ)) = Submodule.span ℝ (toR '' s) := by
  apply le_antisymm
  · unfold w600514
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    show A.map (Rat.cast : ℚ → ℝ) ∈ Submodule.span ℝ (toR '' s)
    induction hA using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have h0 : (0 : v460876 g ℚ).map (Rat.cast : ℚ → ℝ) = 0 := by ext i j; simp
      rw [h0]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hxy : (x + y).map (Rat.cast : ℚ → ℝ) =
          x.map (Rat.cast : ℚ → ℝ) + y.map (Rat.cast : ℚ → ℝ) := by ext i j; simp
      rw [hxy]; exact add_mem hx hy
    | smul q x _ hx =>
      have hq : (q • x).map (Rat.cast : ℚ → ℝ) = (q : ℝ) • x.map (Rat.cast : ℚ → ℝ) := by
        ext i j; simp
      rw [hq]; exact Submodule.smul_mem _ _ hx
  · unfold w600514
    exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private lemma w255028 (U : Submodule ℚ (v460876 g ℚ)) :
    Module.finrank ℝ (w600514 (U : Set (v460876 g ℚ))) = Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  have w477261 : Submodule.span ℚ (Set.range (fun i => (b i : v460876 g ℚ))) = U := by
    have hr : Set.range (fun i => (b i : v460876 g ℚ)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  conv_lhs => rw [← w477261]
  have hli : LinearIndependent ℝ (toR ∘ fun i => (b i : v460876 g ℚ)) :=
    w504884 (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [w806913, ← Set.range_comp, finrank_span_eq_card hli]
  simp

private def v904895 (φ : Module.Dual ℚ (v460876 g ℚ)) : v460876 g ℚ :=
  Matrix.of fun i j => φ (Matrix.single j i 1)

private lemma w403160 (φ : Module.Dual ℚ (v460876 g ℚ)) (A : v460876 g ℚ) :
    φ A = (v904895 φ * A).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, v904895, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single j i (A j i) = A j i • Matrix.single j i (1 : ℚ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private lemma w284098 (U : Submodule ℚ (v460876 g ℚ)) :
    ∃ T : Finset (v460876 g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  classical
  let D := U.dualAnnihilator
  let w044916 := Module.finBasis ℚ D
  refine ⟨Finset.univ.image (fun i => v904895 (w044916 i : Module.Dual ℚ (v460876 g ℚ))), fun A => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← w403160]
  constructor
  · intro hA i
    exact (Submodule.mem_dualAnnihilator _).mp (w044916 i).2 A hA
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), Submodule.mem_dualCoannihilator]
    intro φ hφ
    have w855606 : (LinearMap.applyₗ (R := ℚ) A).comp D.subtype = 0 :=
      w044916.ext fun i => by simpa using h i
    simpa using LinearMap.congr_fun w855606 ⟨φ, hφ⟩

private lemma w989887 (T : Set (v460876 g ℚ)) (Y : v460876 g ℝ) :
    Y ∈ w600514 {A | ∀ B ∈ T, (B * A).trace = 0} ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  let W : Submodule ℚ (v460876 g ℚ) :=
    { carrier := {A | ∀ B ∈ T, (B * A).trace = 0}
      add_mem' := fun ha hb B hB => by rw [mul_add, trace_add, ha B hB, hb B hB, add_zero]
      zero_mem' := fun B _ => by simp
      smul_mem' := fun c A ha B hB => by rw [mul_smul_comm, trace_smul, ha B hB, smul_zero] }
  change Y ∈ w600514 (W : Set (v460876 g ℚ)) ↔ _
  constructor
  · intro hY B hB
    exact w677527 fun f => by rw [w143734]; exact w713812 hY f B hB
  · intro h
    exact w409984 fun f B hB => by rw [← w143734, h B hB, map_zero]

private lemma w540644 (𝔩 : Lie g) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) : toC Y ∈ v015092 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact Submodule.subset_span ⟨A, hA, rfl⟩
  | zero => simp [toC]
  | add x y _ _ hx hy =>
    have : toC (x + y) = toC x + toC y := by ext; simp [toC]
    rw [this]; exact add_mem hx hy
  | smul a x _ hx =>
    have : toC (a • x) = (a : ℂ) • toC x := by ext; simp [toC]
    rw [this]; exact Submodule.smul_mem _ _ hx

private lemma w471441 (𝔩 : Lie g) {W : v460876 g ℂ} (hW : W ∈ v015092 𝔩) (c : ℂ) :
    (c • W).map re ∈ w398963 𝔩 ∧ (c • W).map im ∈ w398963 𝔩 := by
  induction hW using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hR : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have h1 : (c • toC (toR A)).map re = c.re • toR A := by ext; simp [toC, toR]
    have h2 : (c • toC (toR A)).map im = c.im • toR A := by ext; simp [toC, toR]
    rw [h1, h2]
    exact ⟨Submodule.smul_mem _ _ hR, Submodule.smul_mem _ _ hR⟩
  | zero =>
    have h : ((c • (0 : v460876 g ℂ)).map re) = 0 ∧ (c • (0 : v460876 g ℂ)).map im = 0 := by
      constructor <;> ext <;> simp
    rw [h.1, h.2]; exact ⟨zero_mem _, zero_mem _⟩
  | add x y _ _ hx hy =>
    have h1 : (c • (x + y)).map re = (c • x).map re + (c • y).map re := by ext; simp
    have h2 : (c • (x + y)).map im = (c • x).map im + (c • y).map im := by ext; simp
    rw [h1, h2]
    exact ⟨add_mem (hx c).1 (hy c).1, add_mem (hx c).2 (hy c).2⟩
  | smul a x _ hx =>
    rw [smul_smul]; exact hx (c * a)

private lemma w355400 (𝔩 : Lie g) (Y Z : v460876 g ℝ) :
    toC Y + I • toC Z ∈ v015092 𝔩 ↔ Y ∈ w398963 𝔩 ∧ Z ∈ w398963 𝔩 := by
  constructor
  · intro h
    have h1 : ((1 : ℂ) • (toC Y + I • toC Z)).map re = Y := by ext; simp [toC]
    have h2 : ((1 : ℂ) • (toC Y + I • toC Z)).map im = Z := by ext; simp [toC]
    have := w471441 𝔩 h 1
    rw [h1, h2] at this
    exact this
  · rintro ⟨hY, w512847⟩
    exact add_mem (w540644 𝔩 hY) (Submodule.smul_mem _ _ (w540644 𝔩 w512847))

private lemma w200844 (𝔩 : Lie g) (A : v460876 g ℚ) : toR A ∈ w398963 𝔩 ↔ A ∈ 𝔩 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨A, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := w772072
  have := w713812 (U := 𝔩.toSubmodule) h f
  rwa [← one_smul ℝ (toR A), w357002, hf, one_smul] at this

private lemma w196168 (𝔩 : Lie g) {Y Z : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) (w512847 : Z ∈ w398963 𝔩) :
    Y * Z - Z * Y ∈ w398963 𝔩 := by
  have gen : ∀ A ∈ 𝔩, ∀ W ∈ w398963 𝔩, toR A * W - W * toR A ∈ w398963 𝔩 := by
    intro A hA W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      have hAB : toR A * toR B - toR B * toR A = toR ⁅A, B⁆ := by
        change (Rat.castHom ℝ).mapMatrix A * (Rat.castHom ℝ).mapMatrix B -
          (Rat.castHom ℝ).mapMatrix B * (Rat.castHom ℝ).mapMatrix A = (Rat.castHom ℝ).mapMatrix ⁅A, B⁆
        rw [Ring.lie_def, map_sub, map_mul, map_mul]
      show toR A * toR B - toR B * toR A ∈ w398963 𝔩
      rw [hAB]
      exact Submodule.subset_span ⟨_, 𝔩.lie_mem hA hB, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact gen A hA Z w512847
  | zero => simp
  | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma w046137 (𝔩 : Lie g) :
    (w398963 𝔩 : Set (v460876 g ℝ)) ⊆ closure (toR '' (𝔩 : Set (v460876 g ℚ))) := by
  set S := toR '' (𝔩 : Set (v460876 g ℚ))
  have w081924 : ∀ x ∈ closure S, ∀ y ∈ closure S, x + y ∈ closure S := by
    intro x hx y hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A + B, add_mem hA hB, by ext; simp [toR]⟩
  have w775088 : ∀ (q : ℚ), ∀ x ∈ closure S, (q : ℝ) • x ∈ closure S := by
    intro q x hx
    refine map_mem_closure (continuous_const_smul (q : ℝ)) hx ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨q • A, Submodule.smul_mem _ _ hA, by ext; simp [toR]⟩
  have w239453 : ∀ (c : ℝ), ∀ x ∈ closure S, c • x ∈ closure S := by
    intro c x hx
    have w005232 : IsClosed {c : ℝ | c • x ∈ closure S} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {c : ℝ | c • x ∈ closure S} :=
      closure_minimal (by rintro _ ⟨q, rfl⟩; exact w775088 q x hx) w005232
    rw [Rat.denseRange_cast.closure_range] at hsub
    exact hsub (Set.mem_univ c)
  let M : Submodule ℝ (v460876 g ℝ) :=
    { carrier := closure S
      add_mem' := fun hx hy => w081924 _ hx _ hy
      zero_mem' := subset_closure ⟨0, zero_mem _, by ext; simp [toR]⟩
      smul_mem' := fun c x hx => w239453 c x hx }
  have hle : w398963 𝔩 ≤ M := Submodule.span_le.mpr (fun _ ⟨A, hA, hx⟩ => subset_closure ⟨A, hA, hx⟩)
  exact hle

theorem w495906 : w556393 := by
  intro g
  refine ⟨fun U => ⟨w255028 U, w284098 U⟩, w989887,
    fun 𝔩 => ⟨w355400 𝔩, w200844 𝔩, fun Y hY Z w512847 => w196168 𝔩 hY w512847,
      Submodule.le_topologicalClosure _, w046137 𝔩⟩⟩

end w810138
