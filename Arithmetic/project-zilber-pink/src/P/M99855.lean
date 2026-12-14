import P.M53612
import P.M80093
import P.M96860
import P.M41650
import P.M31669
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.H
open Polynomial Finset Matrix w063846 w581521.L

theorem v817048 : w409063 := fun _ h => IntermediateField.mem_bot.1 (w851932.w046201 ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : w148367 n} {S : Finset ℂ} {P : ℚ[X]}
theorem w092314 (K : Type) [Field K] [CharZero K] (x : w295602 n ℚ) : w770129 K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem w454419 (A : w427199 n ℤ) : IsIntegral ℤ (w692049.w277309 A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem w807418 {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem w033987 {t : w295602 n ℚ} (h : w322339 S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    w954675 L (aeval (ad L ℚ t) P) := fun x => w611124 (K := ℂ) (by
  have E := fun {v b} e => w087108 (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, w092314 ℂ x, w092314 ℂ (_ *ᵥ x), ← w644251]
  generalize w770129 ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ w447472 L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ w447472 L ℂ ∘ₗ toLin' g) (fun a w845128 u w012213 => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b w841755 v ev => ?_) _
  have e : w770129 ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [w092314] at w012213 ev ⊢
    rw [v511422, w012213, ev, w758509, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E w012213, E ev, w758509, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a w845128 b w841755 (h.v509008 e z)])
theorem w048642 {y : w295602 n ℝ} (h : y ∈ w715738 L) {t : w295602 n ℚ} (e : ad L ℝ y *ᵥ w729349 t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine w757348 (w396750 h) ?_ (Commute.refl _).neg_right
  have c := w343292 (L := L) y (w729349 t)
  rw [e, w611040] at c
  rw [show w770129 ℝ (ad L ℚ t) = ad L ℝ (w729349 t) from w092314 ℝ t, w814766, mul_neg, ← mul_assoc, w003932, w178655, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (w825663 L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem v384309 (w109143 : w851932.w851079) : w635800 := fun D => by
  classical
  obtain ⟨c, hc⟩ := v537254 v817048 (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
  have eT : ad D.L ℚ (w684624 t) = w692049.w277309 (ad D.L ℤ t) := by
    ext; simp only [ad, w692049.w277309, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [w684624]
  have w445233 : w770129 ℝ (ad D.L ℚ (w684624 t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show w770129 ℝ (ad D.L ℚ (w684624 t)) = ad D.L ℝ (w729349 (w684624 t)) from w092314 ℝ _, w605519, e, neg_zero, zero_smul]
  have h := (w084669 (w048642 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : v568754 (insert 0 (w025910 (ad D.L ℚ (w684624 t)))) := fun σ b => by rw [mem_insert, mem_insert, w420860 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (w973350 (A := ad D.L ℚ (w684624 t))))
  have z := mem_insert_self 0 (w025910 (ad D.L ℚ (w684624 t)))
  have hS : ∀ b ∈ insert 0 (w025910 (ad D.L ℚ (w684624 t))), w125441 b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := w583687 m
    refine ⟨w729108 (eT ▸ w454419 _) ev v0, w605760 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, w092314]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [w684624, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (w025910 (ad D.L ℚ (w684624 t))) = S at h st cd z hS
  obtain ⟨F, W, w492572, w104045, w459039, w367924, w931733, w421781⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den v817048 st (R := C * B) cd one_pos (fun i j => by simpa [eT, w692049.w277309] using w616540 _) (by simpa using hS)
  have w042989 : F 0 = 1 := mul_left_cancel₀ (w367924 0).1 (by rw [← w931733 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := w034678 v817048 st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => w459039 σ b
  obtain ⟨Q, hQ⟩ := w034678 v817048 st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, w459039]
  simp only [id] at hP hQ
  have w674330 : aeval (ad D.L ℚ (w684624 t)) Q * aeval (ad D.L ℚ (w684624 t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (w367924 b).1]).trans (map_one _))
  have w399631 := mul_eq_one_comm.1 w674330
  have hm := w033987 h fun a w845128 b w841755 m => by rw [hP a w845128, hP b w841755, hP _ m, w931733 a w845128 b w841755 m]
  have w971534 : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → w343542 (aeval (ad D.L ℚ (w684624 t)) P) *ᵥ y = y := fun P h =>
    (w087108 w445233 P).trans (by rw [w807418 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have w396367 : ∀ P : ℚ[X], (∀ b ∈ S, w125441 (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (w684624 t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (w684624 t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, w087108 e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 w492572, (w109143 D y hy _ hm (det_ne_zero_of_left_inverse w674330) (w971534 P ((hP 0 z).trans w042989))).1.2.2, _,
    (w109143 D y hy _ (hm.v308409 w399631) (det_ne_zero_of_left_inverse w399631) (w971534 Q (by rw [hQ 0 z, w042989, inv_one]))).1.2.2, w674330, w399631, fun i j =>
    ⟨w396367 P (fun b m => hP b m ▸ (w367924 b).2.1) i j, w396367 Q (fun b m => hQ b m ▸ (w367924 b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl w104045).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (w962675 _ B))
  obtain ⟨G, hG⟩ := w034678 v817048 st (F := id) (w421781 m m0) (fun σ b _ => by rw [map_pow, w459039]) fun _ _ _ => rfl
  have w659517 : aeval (aeval (ad D.L ℚ (w684624 t)) P ^ m) G = ad D.L ℚ (w684624 t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b w841755 => by rw [← aeval_algHom_apply, map_pow, hP b w841755, aeval_X]; exact hG b w841755).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem w659517.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← w659517, w047870 (e.trans (one_smul ℚ a).symm), w807418 (r := 0) (by simpa [w042989] using hG 0 z), zero_smul]
  · rw [← map_pow, w047870 (e.trans (zero_smul ℚ a).symm), w807418 (r := 1) (by simp [hP 0 z, w042989]), one_smul]

theorem den (sp : w851932.w973852) (w109143 : w851932.w851079) : w277387 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' w382937 h₀ h ⟨w314287, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, w036862 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ w025910 δ, ‖b‖ = 1 := fun δ h =>
    have := w109143 D x w382937.1.1 δ h.1.1 h.2.1 ((w934931 (W := LinearMap.eqLocus (toLin' (w343542 δ)) LinearMap.id)).2
      (fun a m => (w506176 δ a).trans (congrArg w729349 (h.2.2 a m))) w382937.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨w251442 _, w509458.1 m⟩)⟩
  have w942729 : ∀ {g : w427199 D.n ℚ} {v : w295602 D.n ℂ} {b : ℂ} (N : ℕ), w770129 ℂ g *ᵥ v = b • v → w770129 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, w079641⟩ := v094498 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun w966260 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (w084669 s).den v817048 w420860 (R := N) w973350 w314287 (fun i j => by
    have := congrArg (fun B : w427199 D.n ℚ => (B i j : ℂ)) hA
    simp only [w692049.w277309, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ w616540 _) fun b m => by
      obtain ⟨v, v0, e⟩ := w583687 m
      exact ⟨w729108 (hA ▸ w454419 A) (w942729 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x w382937
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ w025910 δ₀, ∃ a : ℂ, w125441 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, w770129 ℂ δ₀ *ᵥ v = b • v → w770129 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := w079641 δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := w583687 m
    exact ⟨r, w729108 i (w942729 N' (hr v e)) v0, (a δ h).2 r ((w084669 (a δ h).1).v509008 (hr v e) v0), hr⟩
  choose Z w512847 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => w942729 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => w942729 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 w966260, h.2.1, of Z, of Z', Matrix.ext fun i j => (w512847 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end w581521.w380013.H
