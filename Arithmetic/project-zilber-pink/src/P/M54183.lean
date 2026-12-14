import P.M49080
import P.M05261

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.L
open Matrix Finset
section
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H X Y h P : 𝔸}

def w980791 (H : 𝔸) : Submodule ℂ 𝔸 := LinearMap.ker (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H + LinearMap.id)
theorem w288319 : X ∈ w980791 H ↔ H * X - X * H = -X := add_eq_zero_iff_eq_neg
theorem w242917 (c : H * H * H = H) {U V W : 𝔸} (a : U ∈ w980791 H) (b : V ∈ w980791 H) (d : W ∈ w980791 H) : U * V * W = 0 := by
  have k : ∀ U ∈ w980791 H, ∀ V ∈ w980791 H, U * V * H = U * V := fun U a V b => by
    have e := w288319.1 b
    have w456038 := (v388482 c (w288319.1 a)).1
    have w475049 := (v388482 c e).1
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      U * w475049 - w456038 * V + (2 : ℂ)⁻¹ • (U * H * e + U * e * (H - 1) - U * e)
  linear_combination (norm := noncomm_ring) U * k V b W d - k U a V b * W + U * V * w288319.1 d
theorem w028138 (c : Commute X Y) : Commute (w651116 X) Y := ((Commute.one_left _).add_left c).add_left ((c.pow_left 2).smul_left _)

theorem w221171 (hh : X * Y - Y * X = h) (hY : h * Y - Y * h = -(Y + Y)) (w763171 : X * P = 0) (w207828 : P * Y = 0) (hP : h * P = P * h)
    (PP : P * P = P) (w824680 : Y * Y * Y = 0) : ∃ p q : 𝔸, (p * p = p ∧ p * P = p) ∧ (q * q = q ∧ q * P = q) ∧ p + q = P * h ∧
      ∀ (t : ℂ) m, Commute m Y → P * (m * (w651116 (-(t • X)) * w651116 (t • Y))) * P =
        P * m * P * (1 - t ^ 2 • p) * P * (1 - t ^ 2 • q) * P := by
  have s1 : X * (Y * P) = P * h := by linear_combination (norm := noncomm_ring) hh * P + Y * w763171 + hP
  have s2 : X * (Y * (Y * P)) = Y * (P * h) + Y * (P * h) - Y * P - Y * P := by
    linear_combination (norm := noncomm_ring) hh * Y * P + hY * P + Y * s1 + Y * hP
  have w624511 : Y * Y * P * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) = 0 := by
    linear_combination (norm := noncomm_ring) X * w824680 * P - hh * Y * Y * P - (hY * Y + Y * hY) * P - Y * Y * hP - Y * s2
  have w080042 : P * (h * (h * h)) = (3 : ℂ) • (P * (h * h)) - (2 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (6 : ℂ)⁻¹ •
      (X * X * w624511 - X * s2 * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) - s1 * (h + h - 1 - 1) * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1))
  have w773159 : P * (h * (h * (h * h))) = (7 : ℂ) • (P * (h * h)) - (6 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) w080042 * h + (3 : ℂ) • w080042
  have r1 : ∀ z, h * (P * z) = P * (h * z) := fun z => by rw [← mul_assoc, hP, mul_assoc]
  have r2 : ∀ z, P * (P * z) = P * z := fun z => by rw [← mul_assoc, PP]
  have x1 : ∀ z, X * (P * z) = 0 := fun z => by rw [← mul_assoc, w763171, zero_mul]
  have w838305 : ∀ z, X * (Y * (P * z)) = P * (h * z) := fun z => by rw [← mul_assoc Y, ← mul_assoc, s1, mul_assoc]
  refine ⟨(2 : ℂ)⁻¹ • ((3 : ℂ) • (P * h) - P * (h * h)), (2 : ℂ)⁻¹ • (P * (h * h) - P * h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by module,
    fun t m c => ?_⟩
  any_goals simp only [w651116, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hP, PP, r1, r2, w080042, w773159]
  · module
  · module
  · have w223984 : ∀ z, P * (m * (Y * z)) = 0 := fun z => by rw [← mul_assoc m, c.eq, mul_assoc, ← mul_assoc, w207828, zero_mul]
    simp only [w651116, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, w763171, s1, s2, x1, w838305, w223984]
    module
end

variable {κ d ι : Type} [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
theorem w279043 {p : Matrix κ κ ℂ} (h : p * p = p) (τ : ℂ) : (1 - τ • p).det = (1 - τ) ^ p.rank := by
  let b := Module.finBasis ℂ (LinearMap.range (toLin' p))
  obtain ⟨B, C, e1, e2⟩ : ∃ (B : Matrix κ (Fin p.rank) ℂ) (C : Matrix (Fin p.rank) κ ℂ), B * C = p ∧ C * B = 1 :=
    ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℂ κ) b (toLin' p).rangeRestrict,
      (LinearMap.toMatrix_comp _ b _ _ _).symm.trans (by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' p),
      (LinearMap.toMatrix_comp b _ b _ _).symm.trans ((congrArg _ (LinearMap.ext (by
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (show p *ᵥ p *ᵥ x = p *ᵥ x by rw [mulVec_mulVec, h])))).trans (LinearMap.toMatrix_id b))⟩
  generalize p.rank = k at B C e1 e2
  rw [← e1, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, e2,
    show (1 : Matrix (Fin k) (Fin k) ℂ) - τ • 1 = (1 - τ) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one,
    Fintype.card_fin]

theorem w879887 {H : Matrix κ κ ℂ} {X Y h : ι → Matrix κ κ ℂ} {B : Matrix κ d ℂ} {C : Matrix d κ ℂ} (c : H * H * H = H)
    (e1 : B * C = w804872 H) (e2 : C * B = 1) (hX : ∀ a, X a ∈ w980791 H) (hY : ∀ a, Y a ∈ w980791 (-H))
    (hh : ∀ a, X a * Y a - Y a * X a = h a ∧ h a * Y a - Y a * h a = -(Y a + Y a))
    (cm : ∀ a b, a ≠ b → Commute (X a) (X b) ∧ Commute (Y a) (Y b) ∧ Commute (X a) (Y b)) :
    ∃ k : ι → ℕ, (∀ a, (w804872 H * h a).trace = k a) ∧ ∀ (t : ι → ℂ) (s : Finset ι),
      (C * (w651116 (-∑ a ∈ s, t a • X a) * w651116 (∑ a ∈ s, t a • Y a)) * B).det = ∏ a ∈ s, (1 - t a ^ 2) ^ k a := by
  classical
  have c' : -H * -H * -H = -H := by linear_combination (norm := noncomm_ring) -c
  have w246440 : ∀ Z : Matrix d κ ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have w156478 : ∀ Z : Matrix d d ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  choose p q p1 w087246 w837989 z using fun a => w221171 (P := w804872 H) (hh a).1 (hh a).2 (v388482 c (w288319.1 (hX a))).1 (by
      linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (v388482 c' (w288319.1 (hY a))).2.1) (by
      have k : Commute (h a) H := by
        rw [← (hh a).1]
        show _ * _ = _ * _
        linear_combination (norm := noncomm_ring) X a * w288319.1 (hY a) - w288319.1 (hX a) * Y a - w288319.1 (hY a) * X a + Y a * w288319.1 (hX a)
      exact (((k.mul_right k).sub_right k).smul_right _).eq) (by rw [← e1, Matrix.mul_assoc, w246440])
    (w242917 c' (hY a) (hY a) (hY a))
  have dt : ∀ (p : Matrix κ κ ℂ) (τ : ℂ), p * p = p ∧ p * w804872 H = p → (C * ((1 - τ • p) * B)).det = (1 - τ) ^ p.rank :=
    fun p τ k => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, e2, det_one_sub_mul_comm, Matrix.mul_assoc, e1, smul_mul_assoc, k.2,
        w279043 k.1]
  refine ⟨fun a => (p a).rank + (q a).rank, fun a => by
    rw [← w837989, trace_add, w174642.w942788.w507060 (p1 a).1, w174642.w942788.w507060 (w087246 a).1, Nat.cast_add], fun t s => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [w651116, e2]
  | insert a s ha ih =>
    have n : ∀ b ∈ s, b ≠ a := fun b m => ne_of_mem_of_not_mem m ha
    have m1 := neg_mem (sum_mem fun b (_ : b ∈ s) => (w980791 H).smul_mem (t b) (hX b))
    have w066881 := neg_mem ((w980791 H).smul_mem (t a) (hX a))
    have w894543 := sum_mem fun b (_ : b ∈ s) => (w980791 (-H)).smul_mem (t b) (hY b)
    have w258653 := (w980791 (-H)).smul_mem (t a) (hY a)
    have w456038 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).1.smul_left (t b)
    have w475049 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.1.smul_left (t b)
    have w303567 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.2.smul_left (t b)
    have w824431 := Commute.sum_left s _ _ fun b m => (cm a b (n b m).symm).2.2.symm.smul_left (t b)
    have := congrArg (fun M => (C * M * B).det) (z a (t a) _ ((w028138 w303567.neg_left).mul_left (w028138 w475049)))
    rw [sum_insert ha, sum_insert ha, prod_insert ha, add_comm (t a • X a), add_comm (t a • Y a), neg_add,
      w451417 (w456038.smul_right _).neg_left.neg_right.eq (w242917 c m1 w066881 w066881) (w242917 c m1 m1 w066881),
      w451417 (w475049.smul_right _).eq (w242917 c' w894543 w258653 w258653) (w242917 c' w894543 w894543 w258653),
      (w028138 (w028138 (w824431.smul_right (t a)).neg_right).symm).mul_mul_mul_comm, ← ih, pow_add, ← dt _ _ (p1 a), ← dt _ _ (w087246 a),
      mul_comm, ← det_mul, ← det_mul]
    simpa only [← e1, Matrix.mul_assoc, w246440, w156478, e2, Matrix.mul_one] using this

end w581521.L
