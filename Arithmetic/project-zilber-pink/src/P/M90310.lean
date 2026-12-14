import P.M23524
import P.M33718

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w228282.w580425 (w427383)
open w230523 (v099498 w011396 w062698 w277309)
variable {g r : ℕ}

lemma w049976 {R : Type} [CommRing R] (A : v460876 g R) (y : w228282.w772616 g r R) : w236842 (Fin r) A *ᵥ w427383 y = w427383 (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, w236842, blockDiagonal_apply, w427383, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma w305027 {R : Type} [CommRing R] (u y : w228282.w772616 g r R) : w427383 u ⬝ᵥ w427383 y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, w427383, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma w731992 {χ : w599178 r ℚ} (w419095 : χᵀ = χ) (w u : w228282.w772616 g r ℚ) :
    (χ * w601501 w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [w601501, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, w419095, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma w026724 {τ : w300491 g} {D : ℕ} {P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} (h : w580425.v162158 τ D P)
    {U : Submodule ℚ (w228282.w772616 g r ℚ)} (hU : ∀ w, w ∈ U ↔ w580425.w409063 D P w) {χ : w599178 r ℤ} (hχ : w280460 χ U) {w : w228282.w772616 g r ℚ}
    (hw : w ∈ U) : w277309 P *ᵥ w427383 (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have w150603 : ∀ X : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, w277309 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have w555825 : w277309 (w236842 (Fin r) (J (Fin g) ℤ)) = w236842 (Fin r) (J (Fin g) ℚ) := by
    rw [← w505586]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : w277309 P * w277309 P = (D : ℚ) • w277309 P := by
    rw [w150603, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (w277309 P)ᵀ * w236842 (Fin r) (J (Fin g) ℚ) = w236842 (Fin r) (J (Fin g) ℚ) * w277309 P := by
    have := congrArg w277309 h.2.2.1
    rwa [w150603, w150603, map_mul, map_mul, ← w150603 (w236842 _ _), w555825] at this
  have w419095 : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : w236842 (Fin r) (J (Fin g) ℚ) *ᵥ (w277309 P *ᵥ w427383 (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (w277309 P *ᵥ x) (i, j))).2 (by
      change w277309 P *ᵥ (w277309 P *ᵥ x) = (D : ℚ) • w277309 P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w049976]
    refine (w305027 (of fun i j => (w277309 P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((w731992 w419095 _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (w236842 (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, w236842, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : v460876 g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → v460876 g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma w379688 {τ : w300491 g} {D : ℕ} {P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} (h : w580425.v162158 τ D P)
    {U : Submodule ℚ (w228282.w772616 g r ℚ)} (hU : ∀ w, w ∈ U ↔ w580425.w409063 D P w) {χ : w599178 r ℤ} (hχ : w280460 χ U) {w : w228282.w772616 g r ℝ}
    (hw : w ∈ w821985 ℝ U) : w230523.w343542 (w277309 P) *ᵥ w427383 w = (D : ℝ) • w427383 w ∧ 
      w230523.w343542 (w277309 P) *ᵥ w427383 (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : w228282.w772616 g r ℝ, w427383 (a + b) = w427383 a + w427383 b := fun _ _ => rfl
  have w356495 : ∀ (t : ℝ) (a : w228282.w772616 g r ℝ), w427383 (t • a) = t • w427383 a := fun _ _ => rfl
  have v0 : w427383 (0 : w228282.w772616 g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, w427383, w230523.w343542, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (w026724 h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, w427383, w230523.w343542, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, w356495, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma w365032 (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma w375358 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma w101533 (s : w300491 r) (A : w599178 r ℤ) : ∑ j, w555943 s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : w418755) : w580425.w087860 := by
  intro E h0 h1 w983981 w314679 w888237 w942729 dg g
  refine w580425.w583910 (w479701 E h0 h1 w888237 w942729 dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, w314679⟩ := w314679 g r
  obtain ⟨c₁, b₁⟩ := (w580425.w682678.v224196.add (((((w580425.w682678.const 4).mul ((w580425.w682678.v011996.pow e).pow 2)).mul w580425.w682678.v011996).add w580425.w682678.v224196).pow c)).add
    ((((w580425.w682678.const (2 * r * c)).mul ((((w580425.w682678.const r).mul w580425.w682678.v011996).pow 2).add w580425.w682678.v122109)).mul (w580425.w682678.const (C + 2))).add
      ((w580425.w682678.v224196.mul (w580425.w682678.v011996.pow e)).pow (Fintype.card (w613553 g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 w073512 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : v918804 T ∈ w499241 g := hT.2
  have w279962 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have w612395 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at w612395
  obtain ⟨D, P, hD, pj, hU⟩ := w314679 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have w109557 := pj.1
  have w848221 : (D : ℝ) ≠ 0 := by exact_mod_cast w109557.ne'
  have w358612 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (w613553 g × Fin r) := by positivity
  have w862949 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have w343697 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ w809299 => ?_⟩
  have a1 : w230523.w343542 (w277309 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • w230523.w343542 (w277309 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [w230523.w343542, w277309, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have w791763 : ∀ {R : Type} [CommRing R] (A : v460876 g R), w236842 (Fin r) (-A) = -w236842 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, w118748, key⟩ := w983981.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨w109557, by
    have w042049 : Pᵀ * w236842 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (w236842 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [w791763, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, w042049]
    rw [pj.2.2.1]; module, by
    have : w236842 (Fin r) (w040329 (v918804 T)) * w230523.w343542 (w277309 P) = w230523.w343542 (w277309 P) * w236842 (Fin r) (w040329 (v918804 T)) := pj.2.2.2
    change _ * w230523.w343542 _ = w230523.w343542 _ * _
    rw [a1, w791763]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show w228282.w343542 (w277309 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have w314287 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, w049006, fd, le, w614456, w973183, w627666, w512847, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero w314287)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have w277002 : ∀ i j, w343542 (w733864 q v₀) i j = v₀ i j / q := fun i j => by simp [w343542, w733864, div_eq_inv_mul]
  have w938532 : ∀ (A : w599178 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : w613553 g × Fin r → ℤ,
      v364617 k' Z (r * a) (r * a) ((∏ j, w062698 (-J (Fin g) ℤ) (v099498 N' fun i => x (i, j)) (w645496.w309952 (v918804 T))
        fun i => w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := v364617.v227210 (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => v269580 (v918804 T) (v099498 N' fun i => x (i, j)) ((w340883 T + w343542 (w733864 q v₀)) *ᵥ w011396 fun i => A i j) *
        ex (w555943 (v873229 T (w733864 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := w335960 d w314287 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := w335960 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ w314287 (v₀ *ᵥ fun i => A i j)
      rw [← w360421 v₀ w277002, w981806] at e2
      rw [v873229, w692129, e1, e2, ← w989142, mul_div_assoc]
      exact v364617.v485831 N2 w973183 (w577079 w314287 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← w375358, ← Finset.sum_div] at this
    simp only [w881130]
    exact this
  have w456816 := ((w645496.w307556 E.fr.w831488 E.fr.w587991 (w645496.v560712 E.fr.w831488) g).2 _ hτ).1
  have w540321 := nz _ _ _ _ g w456816 (w645496.v720774 g _ hτ)
  have two : ∀ A B : w599178 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • w230523.w343542 (w277309 P) - (D : ℝ) • 1) *ᵥ w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        w427383 ((w340883 T + w343542 (w733864 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ v364617 k' Z (r * a) (r * a) F ∧
      v364617 k' Z (r * a + (Finset.univ : Finset (w613553 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => w540321 fun i => w427383 ((w340883 T + w343542 (w733864 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, w456038⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have w475049 := w456038 (w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at w475049
    refine ⟨_, _, ?_, w938532 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      v364617.v078602 _ fun m => v364617.v485831 N2 w973183 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (w938532 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (w365032 _)) (pow_ne_zero _ w049006)
      have : v099498 2 (fun i => ((η j i : ℕ) : ℤ)) = w230523.w755921 (η j) := by ext i; simp [v099498, w230523.w755921]
      rw [this]; exact mul_ne_zero (w335586 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← w475049]
      ring
  obtain ⟨r1, r2⟩ := w379688 pj hU hχ mem
  have va : ∀ a b : w228282.w772616 g r ℝ, w427383 (a + b) = w427383 a + w427383 b := fun _ _ => rfl
  have w356495 : ∀ a b : w228282.w772616 g r ℝ, w427383 (a - b) = w427383 a - w427383 b := fun _ _ => rfl
  have w684624 : ∀ (R : Type) [CommRing R] (A : w599178 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have w802905 : ∀ i j, |(1 : w599178 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, w042989, w257478, w276529, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [w802905 i j, w809299 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [w802905 i j, w809299 i j])) (by
      rw [w684624, w684624, map_add, map_sub, map_one, ← w684624, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), w356495,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ w848221]
      module)
  obtain ⟨F', G', w459039, w999378, w016685, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [w684624, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (w365032 _)] at e2
  have w419095 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * v873229 T (w733864 q v₀)).trace +
      (∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [w101533, w101533, w684624, w684624 ℂ (1 - χ), map_add, map_sub, map_one, ← w684624]
    simp only [transpose_add, transpose_sub, transpose_one, w419095, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (v873229 T (w733864 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, w810138.w557246.w958366, ← mul_assoc, mul_left_inj' (w365032 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨w200568, ht⟩ := w941240 (k := k') (x := ![1, β]) h1 w627666 (mul_ne_zero (mul_ne_zero w118748 w459039) w042989)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact w016685.mul w257478, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact w276529.mul w999378⟩)
  have := pt.2.1
  have p0 := w119054 h0 (w382528 h0 (ne T hT) pt.2.2.2.1).2
  have w392035 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast w073512.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, w614456.trans (Nat.mul_le_mul_left _ ?_), by simpa using w200568 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have w105579 : ((Finset.univ : Finset (w613553 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (w613553 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have w986238 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [w986238, Nat.cast_add C] at w612395
    generalize r * a = b at ht w612395
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w612395 (by linarith))
    have := mul_le_mul_of_nonneg_left w512847 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg w358612 p0, mul_nonneg w862949 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end w228282.w557246
