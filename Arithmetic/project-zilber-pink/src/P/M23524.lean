import P.M14385
import P.M73798

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w230523 (v099498 w011396 w062698)
variable {g r : ℕ}

lemma w230332 (E : Ext) (M : ℕ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (k : w247873 g r M) :
    co M T k = w161593 T (v099498 M fun i => ((k.2 i : ℕ) : ℤ)) (w569478 k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, w161593, v892529]
  simp only [← w742841, Rat.cast_intCast]
  congr 2
lemma w094199 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma w505586 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
lemma w760938 (τ : w300491 g) (x y z : w613553 g → ℝ) {γ : v460876 g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-w296653 (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * w062698 (-J (Fin g) ℤ) x (w645496.w309952 τ) (z + y) =
      ex ((-w296653 x z / 2 : ℝ) : ℂ) * v269580 τ (x + z) y := by
  have : w296653 (γ *ᵥ z) (γ *ᵥ y) = w296653 z y := by
    rw [w296653, w296653, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, w881130, v255247, v255247, w244522, w558524, ← add_assoc, ← mul_assoc, ← mul_assoc, ← w810138.w557246.w958366,
    ← w810138.w557246.w958366]
  congr 2; push_cast; ring
lemma w465415 {N q : ℕ} (h : q ∣ N) (w314287 : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, w810138.w557246.w158689, pow_mul, v116123 n (w810138.w557246.w922891 (left_ne_zero_of_mul w314287)).pow_eq_one, one_pow]

theorem v156560 : w580425.w307635 := by
  intro E h0 h1 w983981 w888237 w942729 dg g
  refine w580425.w583910 (w479701 E h0 h1 w888237 w942729 dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((w580425.w682678.const (2 * M)).mul (w580425.w682678.v011996.pow 2)).add w580425.w682678.v224196).pow c).add
    (((w580425.w682678.const (c * (r ^ 2 + 1))).mul (w580425.w682678.const (C + 1 + Fintype.card (w247873 g r M)))).add
      ((w580425.w682678.v224196.mul w580425.w682678.v011996).pow (Fintype.card (w613553 g))))
  refine ⟨c₁, fun T k α D w794211 w837989 ⟨w109557, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.w222759.2.1 g r).1 ℚ).1 α).1 w837989
  have hT := w794211.1
  have hτ : v918804 T ∈ w499241 g := hT.2
  obtain ⟨eT, w605006, -⟩ := (E.w222759.2.2.1 g r).1 T hT
  have e' := ((E.w222759.2.2.1 g r).2.1 _ hτ (w340883 T) _ w605006).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', w137440, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, w823203, -⟩ := (E.w222759.2.2.1 g r).2.1 _ hτ' (toR γ * w340883 T + w343542 b)
    (w833695 T + v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T))) (w605006.add (IsSymm.map
    ((hs.map _).add ((((E.w222759.1 g r).1 ℝ 0 0 0 0 0 (w343542 b) (toR γ * w340883 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have w721935 : (D : ℚ) ≠ 0 := by exact_mod_cast w109557.ne'
  have w848221 : (D : ℝ) ≠ 0 := by exact_mod_cast w109557.ne'
  have en : ∀ p q, v453658 γ b s (w694113 g r p) (w694113 g r q) = A (w694113 g r p) (w694113 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (w694113 g r p)) (w694113 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ w721935]
  let A₀ : v460876 g ℤ := of fun i j => A (w694113 g r (.inl i)) (w694113 g r (.inl j))
  let B : w228282.w772616 g r ℤ := of fun i j => A (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))
  let S : w599178 r ℤ := of fun i j => A (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j)))
  have a0 : v886128 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [v453658, w683382, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ w721935]; rfl
  have w277002 : ∀ i j, w343542 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [v453658, w683382, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [w343542, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, w555943 (v708981 (w343542 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : w343542 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((w343542 b)ᵀ * J (Fin g) ℝ * w343542 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [v453658, w683382, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← w094199, w343542, map_apply, this]
      simp only [toR, w343542, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := w927824 (w343542 b *ᵥ w011396 m) (w343542 b *ᵥ w011396 m)
    rw [w737881, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, w030973,
      show w296653 (w343542 b *ᵥ w011396 m) (w343542 b *ᵥ w011396 m) = 0 by linarith, smul_zero, add_zero]
    simp only [w011396, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : v460876 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have w150603 : ∀ X : v460876 g ℤ, v886128 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), w094199] at this
  have w731638 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (v886128 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have w969539 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : v460876 g ℤ) i j / D := fun i j => by
    have : toR (v886128 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [w150603, map_neg, map_mul, map_mul, ← w150603 (J _ _), w505586, tr, map_neg, map_mul, map_mul, ← tr (J _ _), w094199,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, v886128, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ w848221]
  obtain ⟨σ, n, x, w118748, key⟩ := w983981.1 g A₀ D w109557 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change v886128 _ = v886128 _
      have : v886128 A₀ᵀ = (v886128 A₀)ᵀ := rfl
      rw [w150603, w150603, map_mul, map_mul, map_zsmul, ← w150603, ← w150603, ← w150603, this, a0, w505586, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, w137440, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ w731638))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ w848221] at key
  have w314287 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, w049006, fd, le, w614456, w973183, w627666, w512847, ok⟩ := V T k w794211 (2 * M * D ^ 2) r (Finset.univ.image w569478)
    (Nat.pos_of_ne_zero w314287) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [w569478]
      · simp only [w569478, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 w823203
  obtain ⟨w200568, ht⟩ := w941240 (k := k') h1 w627666 (div_ne_zero w118748 w049006) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := w335960 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := w335960 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ w569478 p.1)
    rw [← w360421 B w277002, w981806] at e2
    obtain ⟨a₃, w694113⟩ := w335960 (N := D * (M * D)) ⟨2, by ring⟩ w314287 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← w360421 _ w969539] at w694113
    have w033666 : v099498 (M * D) a₁ + v099498 (M * D) a₂ = toR γ *ᵥ v099498 (2 * M * D ^ 2) a₃ := by
      rw [← w694113, mulVec_mulVec, w731638, one_mulVec, w989142]
    choose x' hx using fun m => w335960 (N := 2 * D ^ 2) ⟨M, by ring⟩ w314287 (x m)
    have sh := w692129 (w913766 γ (v918804 T)) (v099498 (M * D) a₁) (w343542 b) (toR γ * w340883 T) (w833695 T + v708981 (w343542 s)) (w569478 p.1)
    rw [e2, w033666, v255247 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, w088459 (w833695 T) (v708981 (w343542 s)), add_div, s0,
      w810138.w557246.w958366] at sh
    have fin : σ / ϑ * co M (w913766 (v453658 γ b s) T) p = ∑ m, ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-w296653 (v099498 (2 * M * D ^ 2) (x' m)) (v099498 (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (w161593 T (v099498 (2 * M * D ^ 2) (x' m + a₃)) (w569478 p.1) / ϑ)))) := by
      have w425014 : v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) =
          v708981 (w343542 s) + v708981 ((2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [w230332 E M m', w161593, t1, t2, w823203, e1, w425014, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have w456038 := congrArg (· * (ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-w296653 (toR γ *ᵥ v099498 (2 * M * D ^ 2) a₃) (toR γ *ᵥ w340883 T *ᵥ w011396 (w569478 p.1)) / 2 : ℝ) : ℂ) *
        (ex (w555943 (w833695 T) (w569478 p.1) / 2) * ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (v099498 (2 * M * D ^ 2) a₃ + w340883 T *ᵥ w011396 (w569478 p.1)))
      simp only [Finset.sum_mul] at w456038
      refine Eq.trans (by ring) (w456038.trans (Finset.sum_congr rfl fun m _ => ?_))
      have w221971 : w228282.w221971 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := w760938 (v918804 T) (v099498 (2 * M * D ^ 2) (x' m)) (w340883 T *ᵥ w011396 (w569478 p.1)) (v099498 (2 * M * D ^ 2) a₃) g2
      rw [w221971, hx, w161593, w989142, ← w555943]
      linear_combination (ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (w555943 (w833695 T) (w569478 p.1) / 2) * ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact v364617.v078602 _ fun m => v364617.v485831 N2 w973183 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, w577079 (by positivity),
        one_pow]) (v364617.v485831 N2 w973183 (w465415 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (v364617.v485831 N2 w973183
          (w465415 ⟨M ^ 2, by ring⟩ N2 _) (v364617.v485831 N2 w973183 (w577079 w314287 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := w794211.2.1
  obtain ⟨al, w741901⟩ := w382528 h0 (ne T hT) w794211.2.2.2
  have p0 := w119054 h0 al
  have p1 := w391980 h0 h1 al w741901
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have w236842 := (b₁ (D + 2) (by linarith)).2
  have w087246 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have w105579 : ((Finset.univ : Finset (w613553 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (w613553 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht w236842
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at w236842
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have w450000 : (0 : ℝ) ≤ Fintype.card (w247873 g r M) := Nat.cast_nonneg _
  have w358612 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (w613553 g) := by positivity
  have w862949 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, w614456.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le w794211.2.2.1, w200568⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := w087246.trans (le_trans (le_add_of_nonneg_right (by positivity)) w236842)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right w236842 (by linarith))
    have := mul_le_mul_of_nonneg_left (w512847.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg w358612 p0, mul_nonneg w862949 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 w450000]

end w228282.w557246
