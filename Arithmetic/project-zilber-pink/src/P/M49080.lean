import P.M32929

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def w415392 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def w804872 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def w646443 (H v : 𝔸) : Prop := w415392 H * v * (1 - w415392 H) = 0 ∧ (1 - w804872 H) * v * w804872 H = 0

theorem w139403 (h : H * H * H = H) : H * w804872 H = -w804872 H := by
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem w055057 (h : H * H * H = H) : H * w415392 H = w415392 H := by
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem v388482 (h : H * H * H = H) (e : H * W - W * H = -W) : W * w804872 H = 0 ∧ w415392 H * W = 0 ∧ W ^ 3 = 0 := by
  have w456038 : W * w804872 H = 0 := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have w475049 : W * W * H = W * W := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * w456038 - w456038 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨w456038, ?_, ?_⟩
  · linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * w475049 - w475049 * W + W * W * e
theorem w392085 (h : H * H * H = H) (e : H * H' - H' * H = H - H') : w415392 H * w415392 H' = w415392 H ∧ w804872 H' * w804872 H = w804872 H := by
  obtain ⟨w456038, w475049, -⟩ := v388482 (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : w415392 H * H' = w415392 H := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) w475049 + (2 : ℂ)⁻¹ • h
  have b : H' * w804872 H = -w804872 H := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) w456038 + (2 : ℂ)⁻¹ • h
  generalize w415392 H = P at a ⊢
  generalize w804872 H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem w169351 (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem w646443.v159054 (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : w646443 H v) : w646443 H' v := by
  obtain ⟨f1, f2⟩ := w392085 h e
  obtain ⟨w207706, w816711⟩ := w392085 h' (w169351 e)
  constructor
  · linear_combination (norm := noncomm_ring) w415392 H' * k.1 * (1 - w415392 H') - w207706 * v * (1 - w415392 H') - w415392 H' * w415392 H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - w804872 H') * k.2 * w804872 H' - (1 - w804872 H') * v * w816711 - f2 * v * w804872 H * w804872 H'
theorem w938854 (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem w593613 (e : g' * g = 1) : w415392 (g * H * g') = g * w415392 H * g' := by
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem w667727 (e : g' * g = 1) : w804872 (g * H * g') = g * w804872 H * g' := by
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem w249593 (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : w646443 (g * H * g') v ↔ w646443 H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [w646443, w646443, w593613 e, w667727 e, ← z (w415392 H * _ * _), ← z ((1 - w804872 H) * _ * _)]
  generalize w415392 H = P
  generalize w804872 H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def w651116 (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem w083234 {A : 𝔸} (h : A ^ 3 = 0) : w651116 A * w651116 (-A) = 1 := by
  simp only [w651116]
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem w451417 {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : w651116 (A + B) = w651116 A * w651116 B := by
  simp only [w651116]
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem w528160 {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    w651116 A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * w651116 A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [w651116]
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end w581521.L
