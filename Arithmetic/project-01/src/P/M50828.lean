import Mathlib
import P.M52385
import P.M19542
import P.M61749
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w406579 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma w306868 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma w442654 {A : v460876 g ℚ} (h : w238469 A) : w238469 (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold w238469 toR
  rw [← w306868]
  exact e

private lemma w630612 {𝔩 : Lie g} (h : w522554 𝔩) : ∀ Y ∈ w398963 𝔩, w238469 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact w442654 (h A hA)
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold w238469 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma w056216 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) :
    ∀ Y ∈ w398963 𝔩, w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma w796214 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) :
    ∀ Y ∈ w398963 𝔩, w040329 τ * Y * w040329 τ ∈ w398963 𝔩 := by
  intro Y hY
  have w513829 : w040329 τ * w040329 τ = -1 := ((w550940 g).1 τ h.1).1
  have e : w040329 τ * Y * w040329 τ = -Y - (1 / 2 : ℝ) •
      (w040329 τ * (w040329 τ * Y - Y * w040329 τ) - (w040329 τ * Y - Y * w040329 τ) * w040329 τ) := by
    have e1 : w040329 τ * (w040329 τ * Y - Y * w040329 τ) - (w040329 τ * Y - Y * w040329 τ) * w040329 τ =
        (w040329 τ * w040329 τ) * Y - (2 : ℝ) • (w040329 τ * Y * w040329 τ) + Y * (w040329 τ * w040329 τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, w513829, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (w056216 h _ (w056216 h Y hY)))

private lemma w570338 {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma w568838 {τ : w300491 g} (hτ : τ ∈ w499241 g) {Y : v460876 g ℝ} (hY : w238469 Y)
    (h0 : Y ≠ 0) : 0 < (Y * (w040329 τ * Y * w040329 τ)).trace := by
  obtain ⟨w303204, -, hq, -⟩ := (w550940 g).1 τ hτ
  have w632629 : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, w632629]
    simp
  have w681560 : w814766 τ * (-(w040329 τ * J (Fin g) ℝ)) = 1 := by
    rw [w814766, neg_mul_neg, mul_assoc, ← mul_assoc (w040329 τ), w303204, neg_one_mul, mul_neg, w632629, neg_neg]
  have hP : (w814766 τ)⁻¹ = -(w040329 τ * J (Fin g) ℝ) := inv_eq_right_inv w681560
  have w094430 := hq.inv
  rw [hP] at w094430
  have e : Y * (-(w040329 τ * J (Fin g) ℝ)) * Yᵀ * w814766 τ =
      Y * (w040329 τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * w040329 τ) := by
    simp only [w814766, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact w570338 w094430 hq h0

private lemma w319701 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) :
    ∀ Y ∈ w398963 𝔩, (∀ Z ∈ w398963 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY w512847
  by_contra h0
  have hpos := w568838 h.1 (w630612 h.2.1 Y hY) h0
  rw [w512847 _ (w796214 h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma w483862 (M : v460876 g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma w932727 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have w512847 : ∀ Z ∈ w398963 𝔩, (toR A * Z).trace = 0 := by
    intro Z w512847
    induction w512847 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, w483862, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := w319701 h _ (w406579 hA) w512847
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def w196804 (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : v460876 g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma w131144 {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : v460876 g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (w196804 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [w196804] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (w196804 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [w196804, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma w440555 {ι : Type} [Fintype ι] (P : ι → v460876 g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : v460876 g ℤ, v886128 B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [v886128, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma w778206 {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : w613553 g × w613553 g → v460876 g ℤ)
    (hB : ∀ q, v886128 (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • v886128 (single q.1 q.2 1) - v886128 (B q)) * Y).trace = 0) :
    v547096 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : v886128 (v987712 (fun p q => B q p.1 p.2) A) = ∑ q : w613553 g × w613553 g, (A q.1 q.2 : ℚ) • v886128 (B q) := by
    ext i j
    simp [v987712, v886128, Matrix.sum_apply, mul_comm]
  have hA : v886128 A = ∑ q : w613553 g × w613553 g, (A q.1 q.2 : ℚ) • v886128 (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [v886128]
    · rintro q - hq
      have w713276 : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [v886128, w713276]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • v886128 A - v886128 (v987712 (fun p q => B q p.1 p.2) A) =
      ∑ q : w613553 g × w613553 g, (A q.1 q.2 : ℚ) • ((N : ℚ) • v886128 (single q.1 q.2 1) - v886128 (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma w053199 {R : Type} [CommRing R] (w : w662671 g R) (Y : v460876 g R) :
    v987712 w Y = ∑ q : w613553 g × w613553 g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [v987712, Matrix.sum_apply, mul_comm]

private lemma w609482 {R : Type} [CommRing R] (w : w662671 g R) (q : w613553 g × w613553 g) :
    v987712 w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [v987712, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma w243886 {R : Type} [CommRing R] (Y : v460876 g R) :
    Y = ∑ q : w613553 g × w613553 g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma w510758 (M : v460876 g ℤ) : toR (v886128 M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, v886128]

private lemma w229953 (M M' : v460876 g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma w751683 {𝔩 : Lie g} {N : ℕ} {v : w662671 g ℤ} (w573381 : v547096 𝔩 N v) (Y : v460876 g ℝ) :
    v987712 (v.map (Int.cast : ℤ → ℝ)) Y ∈ w398963 𝔩 := by
  rw [w053199]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := w406579 (w573381.2 (single q.1 q.2 1)).1
  rw [w510758, w609482] at h
  convert h using 1
  ext i j
  simp

private lemma w925126 {𝔩 : Lie g} {N : ℕ} {v : w662671 g ℤ} (w573381 : v547096 𝔩 N v) (Y : v460876 g ℝ) :
    ∀ Z ∈ w398963 𝔩, (((N : ℝ) • Y - v987712 (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z w512847
  induction w512847 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - v987712 (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have w054985 : ∀ q : w613553 g × w613553 g,
        toR ((N : ℚ) • v886128 (single q.1 q.2 1) - v886128 (v987712 v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [w609482]
      ext i j
      simp only [toR, v886128, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - v987712 (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : w613553 g × w613553 g, Y q.1 q.2 •
        toR ((N : ℚ) • v886128 (single q.1 q.2 1) - v886128 (v987712 v (single q.1 q.2 1))) := by
      rw [w053199]
      conv_lhs => arg 1; arg 2; rw [w243886 Y]
      simp only [w054985, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← w229953, w483862, (w573381.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma w789000 (A B C : v460876 g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma w284781 (A B C : v460876 g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (v460876 g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : v460876 g ℝ → v460876 g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (w118788 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem w118788

private lemma w297022 (Y : v460876 g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (w118788 Y))).symm

omit hnd in
private lemma w994472 (hN : N ≠ 0) (Y Z : v460876 g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := w118788 Z (e Y) (hmem Y)
  have h2 := w118788 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma w549727 {J : v460876 g ℝ} (w513829 : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : v460876 g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (w513829 _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z w512847 => ?_)
  have a1 := w118788 (J * Y - Y * J) Z w512847
  have a2 := w118788 Y _ (w513829 Z w512847)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, w789000 J Y Z, w789000 J (e Y) Z, ← a2]
  ring

private lemma w839505 (hN : N ≠ 0) (w751357 : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : v460876 g ℝ} (w513829 : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have w298117 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z w512847
    rw [hW, smul_mul_assoc, trace_smul, w118788 J Z w512847, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z w512847 => ?_), w298117 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (w513829 Y hY) (w751357 _ hA Y hY)
  · rw [w284781]
    exact w298117 _ (w751357 Y hY Z w512847)

end Abstract

theorem w085930 : w311857 := by
  intro g 𝔩 τ h
  have hnd := w319701 h
  have w751357 : ∀ Y ∈ w398963 𝔩, ∀ Z ∈ w398963 𝔩, Y * Z - Z * Y ∈ w398963 𝔩 := ((w495906 g).2.2 𝔩).2.2.1
  have hiff : ∀ N, v699124 (𝔩 : Set (v460876 g ℚ)) N ↔ ∃ v, v547096 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : w613553 g × w613553 g => hD (single q.1 q.2 1)
      exact ⟨_, w778206 hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, w573381⟩
      exact ⟨hN, fun A => ⟨v987712 v A, w573381 A⟩⟩
  have hex : ∃ N, v699124 (𝔩 : Set (v460876 g ℚ)) N := by
    choose P hP w430147 using fun q : w613553 g × w613553 g => w131144 (w932727 h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := w440555 P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, w778206 hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : v886128 (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [v886128, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, w430147 q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have w836963 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨w796214 h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • v987712 (v₀.map (Int.cast : ℤ → ℝ)) (w040329 τ),
      Submodule.smul_mem _ _ (w751683 hv₀ _),
      w839505 hnd (w751683 hv₀) (w925126 hv₀) w836963 w751357 (w056216 h)⟩, ?_⟩
  intro N v w573381
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast w573381.1.ne'
  exact ⟨w751683 w573381, w297022 hnd (w751683 w573381) (w925126 w573381),
    w994472 (w751683 w573381) (w925126 w573381) hN,
    w549727 hnd (w751683 w573381) (w925126 w573381) (w056216 h)⟩

end w810138
