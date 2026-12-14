import Mathlib
import P.M49751
import P.M60207

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w514683 (v : w662671 g ℝ) (X Y : v460876 g ℝ) : v987712 v (X + Y) = v987712 v X + v987712 v Y := by
  ext i j
  simp [v987712, mul_add, Finset.sum_add_distrib]

private lemma w217160 (v : w662671 g ℝ) (a : ℝ) (X : v460876 g ℝ) : v987712 v (a • X) = a • v987712 v X := by
  ext i j
  simp [v987712, Finset.mul_sum, mul_left_comm]

private lemma w125034 (v : w662671 g ℝ) (w : w613553 g × w613553 g → ℝ) :
    v *ᵥ w = fun q => v987712 v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma w751503 (v : w662671 g ℝ) (w : w613553 g × w613553 g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = v987712 v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma w702835 (M M' : v460876 g ℝ) (x y : w613553 g × w613553 g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma w193523 {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma w516085 {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma w747194 {𝔩 : Lie g} (h : w522554 𝔩) {Z : v460876 g ℝ} (w512847 : Z ∈ w398963 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have w513829 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at w512847
    induction w512847 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, w513829] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma w776832 (e : v460876 g ℝ → v460876 g ℝ) (C : v460876 g ℝ) (hC : C * C = -1)
    (w081924 : ∀ X Y, e (X + Y) = e X + e Y) (w239453 : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : v460876 g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using w239453 (-1) X
  have key : ∀ M : v460876 g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, w081924, hneg, hneg, w239453, hcomm, hcomm, ← sub_eq_add_neg]

private lemma w797643 {𝔩 : Lie g} (h : w522554 𝔩) (e : v460876 g ℝ → v460876 g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ w398963 𝔩, (∀ Z ∈ w398963 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ w398963 𝔩) (w441559 : ∀ Y ∈ w398963 𝔩, e Y = N • Y)
    (w166399 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : v460876 g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [w747194 h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z w512847 => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          w747194 h w512847]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, w166399, w166399, w441559 Z w512847, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma w309103 (τ : w300491 g) (hC : w040329 τ * w040329 τ = -1) (X Y : v460876 g ℝ) :
    (Xᵀ * w814766 τ * Y * (w814766 τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (w040329 τ * Y * w040329 τ)).trace := by
  have hinv : (w814766 τ)⁻¹ = -(w040329 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [w814766, neg_mul_neg, show J (Fin g) ℝ * w040329 τ * (w040329 τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (w040329 τ * w040329 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, w814766]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * w040329 τ) * Y * (w040329 τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (w040329 τ * Y * w040329 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem w892844 (w831488 : v804937) (w327293 : w311857) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ w299695.E 10 R₀ ∧ w299695.w509102 g c C := by
  have w578794 := w650836
  obtain ⟨c₁, w747348, hc₁, h₄⟩ := w614009 g c hc R₀ hR hκ hcR
  obtain ⟨c₂, w583709, hc₂, h₁⟩ := w389975 (w613553 g) c₁ hc₁ _ (hR.E 2) (w299695.up (w299695.w079476 hR hκ)) w747348
  rw [w299695.w579519] at w583709
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have w462446 : (min c₁ c₂ ^ 2)⁻¹ ≤ w299695.E 4 R₀ := w299695.w117147 (k := 3) hR (by
    have := w299695.w626886 (w299695.w956890 (k := 3) w747348) (w299695.w956890 w583709); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  obtain ⟨_, -, -, h₁'⟩ := w389975 (w613553 g × w613553 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (w299695.up (w299695.w302924 hR hκ)) w462446
  obtain ⟨C₅, w623347, h₅⟩ := w394268 (w613553 g × w613553 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (w299695.up (w299695.w302924 hR hκ)) w462446
  rw [w299695.w579519] at w623347
  refine ⟨C₅ * (4 * g ^ 2 + 1), w299695.w839805 (k := 9) hR (w299695.w956890 w623347) (by positivity) (by have := w299695.w718892 9 hκ; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear w747348 w583709 w462446 w623347 hcR hκ hR
  set Q := w814766 τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (w578794 (w613553 g) (w613553 g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have w417898 := (w578794 (w613553 g) (w613553 g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((w578794 (w613553 g) (w613553 g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ w417898).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : w040329 τ * w040329 τ = -1 := ((w831488 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, w115381, -, w676242⟩ := w327293 g 𝔩 τ hN
  obtain ⟨v, w573381⟩ := (w115381 N).1 hD
  have w595136 : (0 : ℝ) < N := by exact_mod_cast w573381.1
  obtain ⟨he1, w441559, w166399, w908112⟩ := w676242 N v w573381
  set V : w662671 g ℝ := v.map (Int.cast : ℤ → ℝ)
  have w528567 : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, w125034 V (V *ᵥ _), w751503, w441559 _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine w516085 _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      w702835, w702835, hW'.1.eq, w309103 τ hC,
      w309103 τ hC, w125034 V x, w125034 V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (w040329 τ * v987712 V (Matrix.of fun i j => y (i, j)) * w040329 τ)).trace =
      (J (Fin g) ℝ * (v987712 V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (w040329 τ * (Matrix.of fun i j => y (i, j)) * w040329 τ)).trace
    rw [← w797643 hN.2.1 (v987712 V) N hnd he1 w441559 w166399, w166399,
      w776832 (v987712 V) (w040329 τ) hC (w514683 V) (w217160 V) w908112]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have w592256 : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, w528567, smul_smul]
      congr 1
      field_simp
    have h1 := w193523 _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ w595136] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, w528567, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact w592256) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, w573381.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem w983441 (w831488 : v804937) (w327293 : w311857) : w299695.w568835 := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := w892844 w831488 w327293 g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (w299695.w956890 b) (by positivity)), h.2⟩

end w810138


