import P.M10297
import P.M54520
import P.M80776

namespace w595962

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem w836993.w107785 (p : w836993 P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.v193183 (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [w715680, w715680]))

omit [DecidableEq κ'] in
private theorem w836993.w227578 (p : w836993 P j) (p' : w836993 P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.v193183 ?_⟩
  rw [w132942, w132942, w715680, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem w071226.v873494 (H : w071226 j d) (e : d ∣ k) : w071226 j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem w223412.v873494 (H : w223412 j E d) (e : d ∣ k) : w223412 j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem v431334.w923518 (hE : v431334 j E) (hκ : Fintype.card κ ≤ t) (hS : w687449 j E t) :
    w071226 j (w826873.w991189 (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.w919438
  have w952553 : F.w179268 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (w731685 j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := w952553.w326537 (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.w650114])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [v553761, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem w071226.v806892 (H : w071226 j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    w071226 j d := fun φ => by
  have down : ∀ x : w731685 j', A * x.1 * B ∈ w731685 j := fun x => w396606.1 <| by
    rw [v551114, w357599, w357599, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      w396606.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : w731685 j, B * x.1 * A ∈ w731685 j' := fun x => w396606.1 <| by
    rw [v551114, w357599, w357599, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      w396606.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : w731685 j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem v431334.v576004 {j' : Matrix κ κ ℝ} (hE : v431334 j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (w671894 : D * C = k • 1) (w359147 : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    w223412 j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← w357599, w671894, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← w357599, ← w357599, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, w359147, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.w650114, w671894, smul_smul]

private theorem w957564.w923518 {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : w957564 Λ Ω)
    (p : w836993 P j) (w502884 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : w836993 (w382696 Ω) j') (H : w071226 j' d) : w071226 j d := by
  obtain ⟨-, N, Q, w808578, hQ, hN⟩ := f
  obtain ⟨A, hA, w053395⟩ := p'.w227578 p (T := Q) fun m =>
    ((w502884 _).1 (hQ _ (w030019.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, w635617⟩ := p.w227578 p' (T := N) fun m => w030019.1 ((hN _).1 ((w502884 _).2 ⟨m, rfl⟩))
  refine H.v806892 (p.w107785 ?_) w053395 w635617
  rw [w357599, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, w808578,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem w705118.w027430 {Λ : AddSubgroup (Fin g → ℂ)} (c : w705118 Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (v589840 g) ℂ} {j} (p : w836993 P j)
    (w502884 : ∀ z, z ∈ Λ ↔ ∃ m : v589840 g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, w223412 j E (k * k) := by
  obtain ⟨Ω, N, w976298, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := w974556 w976298
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, w013515⟩ := p.w227578 p' (T := N⁻¹) fun m => w030019.1 (h₁ _ ((w502884 _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.w227578 p (T := k • N) fun m =>
    ((w502884 _).1 (h₂ _ (w030019.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (v589840 g) (v589840 g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.v576004 (D := D) k₀ (p.w107785 ?_) (p'.w107785 ?_) w013515⟩
  · rw [w357599, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [w357599, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem w445874 {β : ℕ → ℕ} (hβ : Computable β) (s : w411605 β) : w714951 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := v259879
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := w823596.w686899.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := w823596.w686899.v038148 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, w823596.w686899.add (w823596.w686899.mul (w823596.w686899.v038148 hs)
      (w823596.w686899.pow (w823596.w686899.add (w823596.w686899.mul hs hs) (.const 1)) hs)) (w823596.w686899.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, w443008, span⟩ := s n K A _ _ _ _ hb hd hK good F.w930496
  obtain ⟨j', w032781, pr⟩ := w974556 fac.1
  obtain rfl : j = j' := w443008.v193183 (w443008.1.trans w032781.1.symm)
  have card : Fintype.card (Fin (8 * w807688.dim A) ⊕ Fin (8 * w807688.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : w687449 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.w923518 F.w154870 F.kernel w443008 (pr.w923518 card span)).v873494
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.w306530 w443008 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).w027430
      (Nat.factorial_ne_zero _) F.w154870 F.kernel).imp
      fun E h => h.v873494 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end w595962
