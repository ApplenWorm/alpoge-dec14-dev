module
public import P.M08993
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace w439130.w056416

open w439130.w611278.v160468

theorem w201937 {O B H ι Θ : Type} [CommRing O] [CommRing B] [CommRing H] [Algebra O B]
    [Algebra O H] [Algebra B H] [IsScalarTower O B H] [Fintype ι] [DecidableEq ι]
    (hinj : Function.Injective (algebraMap B H)) (θ : Θ → B) (W : (ι → Θ) → B)
    (d : ι → Derivation O B H) (c : H)
    (hW : ∀ f, algebraMap B H (W f) = c * (Matrix.of fun a j => d a (θ (f j))).det)
    (w477261 : Submodule.span B (Set.range fun a => KaehlerDifferential.D O B (θ a)) = ⊤)
    (hsep : ∀ ω : Ω[B⁄O], (∀ a, (d a).liftKaehlerDifferential ω = 0) → ω = 0) (f : ι → Θ) :
    Nonempty (w114334 O (fun i => θ (f i)) (W f)) := by
  classical
  set M : Matrix ι ι H := Matrix.of fun a j => d a (θ (f j)) with hM
  let v : Θ → ι → H := fun t a => d a (θ t)
  have w500772 (i : ι) (t : Θ) :
      (Matrix.of fun a j => d a (θ (Function.update f i t j))) = M.updateCol i (v t) := by
    ext a j
    by_cases h : j = i
    · subst h; simp [M, v]
    · simp [M, v, h]
  let lc : (Θ →₀ B) →ₗ[B] Ω[B⁄O] :=
    Finsupp.linearCombination B fun t => KaehlerDifferential.D O B (θ t)
  have hsurj : Function.Surjective lc := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact w477261
  let L : ι → (Θ →₀ B) →ₗ[B] B := fun i =>
    Finsupp.linearCombination B fun t => W (Function.update f i t)
  have hL (i : ι) (x : Θ →₀ B) : algebraMap B H (L i x) =
      c * M.cramer (fun a => (d a).liftKaehlerDifferential (lc x)) i := by
    induction x using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero]
      rw [show (fun _ : ι => (0 : H)) = 0 from rfl]
      simp
    | add x y hx hy =>
      have hxy : (fun a => (d a).liftKaehlerDifferential (lc (x + y))) =
          (fun a => (d a).liftKaehlerDifferential (lc x)) +
            fun a => (d a).liftKaehlerDifferential (lc y) := by
        funext a
        simp
      rw [hxy, map_add, map_add, map_add M.cramer, Pi.add_apply, mul_add, hx, hy]
    | single t b =>
      have w573381 : (fun a => (d a).liftKaehlerDifferential (lc (Finsupp.single t b))) =
          algebraMap B H b • v t := by
        ext a
        simp [lc, v, Algebra.smul_def]
      rw [w573381, map_smul, Pi.smul_apply, Matrix.cramer_apply, ← w500772, smul_eq_mul]
      simp only [L, Finsupp.linearCombination_single, smul_eq_mul, map_mul, hW]
      ring
  have w441061 (i : ι) : LinearMap.ker lc ≤ LinearMap.ker (L i) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply hinj
    rw [hL, hx]
    simp only [map_zero]
    rw [show (fun _ : ι => (0 : H)) = 0 from rfl]
    simp
  let e := lc.quotKerEquivOfSurjective hsurj
  let ℓ : ι → Ω[B⁄O] →ₗ[B] B := fun i =>
    (LinearMap.ker lc).liftQ (L i) (w441061 i) ∘ₗ e.symm.toLinearMap
  have hℓ (i : ι) (x : Θ →₀ B) : ℓ i (lc x) = L i x := by
    have hx : e.symm (lc x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [ℓ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hx,
      Submodule.liftQ_apply]
  have w315315 (i : ι) (ω : Ω[B⁄O]) : algebraMap B H (ℓ i ω) =
      c * M.cramer (fun a => (d a).liftKaehlerDifferential ω) i := by
    obtain ⟨x, rfl⟩ := hsurj ω
    rw [hℓ, hL]
  have w998640 (i : ι) (b : B) :
      (ℓ i).compDer (KaehlerDifferential.D O B) b = ℓ i (KaehlerDifferential.D O B b) := rfl
  refine ⟨⟨fun i => (ℓ i).compDer (KaehlerDifferential.D O B), ?_, ?_⟩⟩
  · intro i j
    apply hinj
    have hcol : (fun a => (d a).liftKaehlerDifferential (KaehlerDifferential.D O B (θ (f j)))) =
        M.transpose j := by
      ext a
      simp [M]
    have hs := Matrix.cramer_transpose_row_self M.transpose j
    rw [Matrix.transpose_transpose, Matrix.det_transpose] at hs
    rw [w998640, w315315, hcol, hs]
    split_ifs with h
    · subst h
      rw [Pi.single_eq_same, hW]
    · rw [Pi.single_eq_of_ne h, mul_zero, map_zero]
  · intro b
    rw [← sub_eq_zero]
    apply hsep
    intro a
    have w652731 := congrFun (Matrix.mulVec_cramer M fun a' => d a' b) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at w652731
    simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
      w998640, w315315, hW, map_sub, sub_eq_zero]
    rw [← hM, mul_assoc, ← w652731, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring

end w439130.w056416
