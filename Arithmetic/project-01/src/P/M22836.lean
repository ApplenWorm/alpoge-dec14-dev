import P.M41282
import P.M25111
import P.M12865

namespace w595962

open w242173.K w242173.K.w561525 Matrix w439130.w611278 MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private w375070 from P.M25111
open private w284197 from P.M40408

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • w502884 m)
include hs ht

private theorem w547702 (h : w421579 Ω') {c : ℂ} (k : ∀ a, w385834 Ω' (S a) = c * w385834 Ω a) (a : V (Fin g)) :
    v159054 1 t (w385834 Ω') (S a) = c * ex (sym (S t) t) * v159054 1 t (w385834 Ω) a := by
  have e₁ := w814401 (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [w722466 h.1, w722466 h.1, w586524, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [v159054, v159054, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366]
  congr 1
  refine w001669 (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [w728276, w370283, w542873, w728079, w129431 (a := w502884 m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem w239142 {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • w502884 u)
    (he : S e = e + (4 : ℝ) • w502884 v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (w502884 m) (w502884 u) + 4 * sym (w502884 m) (w502884 v) + sym (w502884 v) (w502884 u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [w728276, w668331, w370283, w542873, w728079, w129431 (b := t) (a := w502884 _)]
      at e₁ ⊢
    linarith
  simp only [w319795] at key
  exact w001669 _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem w502348 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0)
    (hM : w586307 g ∣ M) (h : w421579 Ω') {κ : ℂ} (e : w071700 M z.Ω = κ • w071700 M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, w443008 Ω' (S a) = N *ᵥ w443008 z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (v422919 M l) = v422919 M l + (2 : ℝ) • w502884 m := by
  obtain ⟨T, -, w573381⟩ := w990149 z M₀ hM h e
  obtain ⟨P, hP⟩ := z.w499241.w867373
  obtain ⟨P', hP'⟩ := h.w867373
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : w443008 Ω' (S a) = T (w443008 z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, v821038 2 z.Ω a = c • v821038 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := w573381 (w443008 z.Ω a)
    rw [z.w499241.w176660, h.w176660, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (w714227 _)]⟩
  have w755921 {W : Matrix (Fin g) (Fin g) ℂ} (hW : w421579 W) (a) : v821038 2 W ((2 : ℝ)⁻¹ • a) = v779970 2 W a := funext fun b => by
    rw [w791820 hW, w242173.K.v821038, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (v422919 M l) = v422919 M l + (2 : ℝ) • w502884 m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • v422919 M l)
    rw [map_smul, w755921 z.w499241, w755921 h] at hc
    have c₀ : c ≠ 0 := fun q => w971493 z.w499241 even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [w284197 z.w499241 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (w629705 h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := w375070 z.w499241 h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [v422919, w586524, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [w240570, w586524, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, w728276]; ring) (fun _ _ _ => by simp [w370283, mul_sub])
    (fun _ _ _ => by simp only [map_add, w668331]; ring) fun _ _ _ => by simp [w542873, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (w157043 (N := B.flip b) fun l =>
    LinearMap.congr_fun (w157043 (N := B (w502884 l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem w378275 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : w586307 g ∣ M) (h : w421579 Ω') {κ : ℂ} (e : w071700 M z.Ω = κ • w071700 M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, v779970 M z.Ω a = κ • v779970 M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := w502348 z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.w499241.w391512 h S.toLinearMap N hN hs fun l => by
    simpa only [v422919, w586524, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have w118672 := (z.w499241.v343910 h M₀ κ).1 (funext fun b => by
    simpa [w242173.K.v821038, v159054, sym, w287139, w071700] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (v422919 M l)) (v422919 M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (w971493 z.w499241 even_two two_ne_zero (v422919 M l))
    rw [w791820 z.w499241, v159054] at hb
    replace hb := right_ne_zero_of_mul hb
    have w779527 : v749107 b = (2 * j : ℝ) • v422919 M (up b) := by
      rw [w971033, v422919, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : v422919 M l + v749107 b = v422919 M (l + (2 * j : ℤ) • up b) := by
      rw [w779527, v422919, v422919, v422919, w240570, w586524, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, w573381⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := w547702 (S := S.toLinearMap) hs hw h hc 0
    have e₂ := w239142 (S := S.toLinearMap) hs hm (w971033 b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, w779527, map_smul, w573381, w586524, Int.cast_natCast]
      module)
    have e₃ : w385834 z.Ω (v422919 M _) = _ := w118672 (l + (2 * j : ℤ) • up b)
    simp only [map_zero, v159054, w313575, Complex.ofReal_zero, mul_zero, w287139, one_mul, zero_add] at e₁
    rw [← v422919, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, w791820 z.w499241, w791820 h, w971033, smul_eq_mul]
  exact ((congrArg (κ * ·) (w547702 (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem w168258 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : w935068 g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : w586307 g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : w421579 Ω) (h' : w421579 Ω')
    (hy : v760179 i y (w667951 M Ω)) (hy' : v760179 i y (w667951 M Ω'))
    {G : MvPolynomial (w935068 g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (w304546 M Ω z) G = 0) ↔ ∀ z, eval (w304546 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : w529675 (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = w855666 b := by
    rw [map_pow, hζ, w855666, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, w040329, v749107]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : w421579 W) {κ : ℂ} (e : w667951 M W = κ • (i ∘ y)) :
      w071700 M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [w360781 hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, w071700, mul_div_cancel_left₀ _ (show w855666 b ≠ 0 from w714227 _)]
  obtain ⟨κ, w568087, e⟩ := hy
  obtain ⟨κ', w389144, e'⟩ := hy'
  have w118672 : w071700 M Ω = (κ / κ') • w071700 M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ w389144]
  obtain ⟨T, hT⟩ := w378275 ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, w568087, null h e⟩ M₀ h₄ hM h' w118672
  have key (a) : eval (w304546 M Ω (w443008 Ω a)) G = 0 ↔ eval (w304546 M Ω' (w443008 Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := w637125 (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := w637125 (M := M) h' (T a)
    have e₁ : w304546 M Ω (w443008 Ω a) = (d * (κ / κ') / d') • w304546 M Ω' (w443008 Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show v779970 M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, w310208 hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero w568087 w389144)) d₀'))]
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨P', hP'⟩ := h'.w867373
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (w304546 M Ω' z) G = 0)).symm)

end w595962
