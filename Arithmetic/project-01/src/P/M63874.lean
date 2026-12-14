import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private def w187597 (R : Type) [CommRing R] (γ : w467740 g) : v460876 g R → v460876 g R :=
  fun b => w919917 R γ b - b

private def w395887 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (w467740 g)) :
    Submodule ℚ (v460876 g R → v460876 g R) :=
  Submodule.span ℚ (w187597 R '' (Γ : Set (w467740 g)))

private def w383638 (R : Type) [Field R] [CharZero R] (a : v460876 g ℚ) : v460876 g R → v460876 g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma w548553 (R : Type) [Field R] [CharZero R] (a : v460876 g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma w192163 (R : Type) [CommRing R] (γ δ : w467740 g) :
    w154094 R (γ * δ) = w154094 R γ * w154094 R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma w000100 (R : Type) [CommRing R] (γ δ : w467740 g) (b : v460876 g R) :
    w919917 R (γ * δ) b = w919917 R γ (w919917 R δ b) := by
  simp only [w919917, _root_.mul_inv_rev, w192163, Matrix.mul_assoc]

private lemma w590397 (R : Type) [CommRing R] (γ : w467740 g) (x y : v460876 g R) :
    w919917 R γ (x + y) = w919917 R γ x + w919917 R γ y := by
  simp only [w919917, Matrix.mul_add, Matrix.add_mul]

private lemma w887482 (R : Type) [Field R] [CharZero R] (γ : w467740 g) (q : ℚ) (x : v460876 g R) :
    w919917 R γ (q • x) = q • w919917 R γ x := by
  simp only [w919917, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma w644464 (R : Type) [CommRing R] (γ δ : w467740 g) :
    w187597 R γ ∘ w187597 R δ = w187597 R (γ * δ) - w187597 R γ - w187597 R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, w187597, w000100]
  rw [show w919917 R γ (w919917 R δ b - b) = w919917 R γ (w919917 R δ b) - w919917 R γ b by
    simp only [w919917, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma w602634 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (w467740 g))
    {f h : v460876 g R → v460876 g R} (hf : f ∈ w395887 R Γ) (hh : h ∈ w395887 R Γ) :
    f ∘ h ∈ w395887 R Γ := by
  have generator : ∀ γ ∈ Γ, w187597 R γ ∘ h ∈ w395887 R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [w644464]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have w579418 : w187597 R γ ∘ (0 : v460876 g R → v460876 g R) = 0 := by
        funext b
        simp [w187597, w919917]
      rw [w579418]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have w081924 : w187597 R γ ∘ (x + y) = w187597 R γ ∘ x + w187597 R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, w187597, w590397]
        abel
      rw [w081924]
      exact add_mem hx hy
    | smul q x _ hx =>
      have w239453 : w187597 R γ ∘ (q • x) = q • (w187597 R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, w187597, w887482, smul_sub]
      rw [w239453]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma w603566 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (w467740 g)) (a : v460876 g ℚ) :
    w306318 R Γ a ↔ w383638 R a ∈ w395887 R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : w383638 R a = ∑ γ ∈ s, c γ • w187597 R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, w246520⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun w246520 b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma w564243 (R : Type) [Field R] [CharZero R] (a a' : v460876 g ℚ) :
    w383638 R (a + a') = w383638 R a + w383638 R a' := by
  funext b
  simp only [w383638, w548553, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma w810013 (R : Type) [Field R] [CharZero R] (q : ℚ) (a : v460876 g ℚ) :
    w383638 R (q • a) = q • w383638 R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [w383638, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma w717758 (R : Type) [Field R] [CharZero R] (a a' : v460876 g ℚ) :
    w383638 R (a * a' - a' * a) =
      w383638 R a ∘ w383638 R a' - w383638 R a' ∘ w383638 R a := by
  funext b
  simp only [w383638, w548553, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma w035986 {a a' : v460876 g ℚ} (ha : w522554 a) (ha' : w522554 a') :
    w522554 (a * a' - a' * a) := by
  unfold w522554 at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def w113061 (Γ : Subgroup (w467740 g)) : LieSubalgebra ℚ (v460876 g ℚ) where
  carrier := {a | w522554 a ∧ w306318 ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold w522554 at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [w603566] at *
      rw [w564243]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [w522554], ?_⟩
    rw [w603566]
    have w579418 : w383638 ℚ (0 : v460876 g ℚ) = 0 := by
      funext b
      simp [w383638]
    rw [w579418]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold w522554 at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [w603566] at *
      rw [w810013]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨w035986 ha ha', ?_⟩
    rw [w603566] at *
    rw [w717758]
    exact sub_mem (w602634 ℚ Γ hs hs') (w602634 ℚ Γ hs' hs)

private lemma w358393 (R : Type) [Field R] [CharZero R] (γ : w467740 g) (b : v460876 g ℚ) :
    (w919917 ℚ γ b).map (Rat.cast : ℚ → R) = w919917 R γ (b.map (Rat.cast : ℚ → R)) := by
  have w217862 : ∀ δ : w467740 g, (w154094 ℚ δ).map (Rat.cast : ℚ → R) = w154094 R δ := by
    intro δ
    ext i j
    simp [w154094]
  simp only [w919917, w548553, map_mul] at w217862 ⊢
  rw [w217862, w217862]

private lemma w304972 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (w467740 g)) (a : v460876 g ℚ)
    (h : w306318 ℚ Γ a) : w306318 R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : v460876 g R →ₗ[R] v460876 g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (w154094 R γ) ∘ₗ LinearMap.mulRight R (w154094 R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (w919917 R γ x - x) := by
    intro x
    simp [F, w919917, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have w547274 : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have w240005 : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have w239453 : ∀ (q : ℚ) (M : v460876 g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : w467740 g) (M : v460876 g ℚ),
        (Rat.castHom R).mapMatrix (w919917 ℚ γ M) = w919917 R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => w358393 R γ M
    simp only [w548553, map_sub, map_mul, map_sum, w547274, Rat.cast_id, w239453, hconj,
      w240005] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have w579418 : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at w579418
  exact sub_eq_zero.1 w579418

theorem w272779 : w455217 := by
  intro g Γ
  exact ⟨⟨w113061 Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨w304972 ℝ Γ a ha, w304972 ℂ Γ a ha⟩⟩

end w810138.w468798
