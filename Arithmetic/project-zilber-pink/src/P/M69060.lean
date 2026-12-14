import P.M21339
import P.M49511
import P.M76420

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.w851393
open Matrix Complex w174642.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma w247127 (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma w187560 (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := w247127 hs h3 hw (W x)
  have b := congrArg W (w247127 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma w850106 (x : V) : W (W (W x)) = 0 := by
  have a := w187560 hs h3 hw (W x)
  have b := congrArg W (w187560 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma w392929 {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := w247127 hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma w579066 {x : V} (h : E x = s • x) : W x = 0 := by
  have a := w392929 hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma w456038 {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, w247127 hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [w392929 hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma w475049 {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [w392929 hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [w579066 hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma v034485 {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have w694113 : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, w694113] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : w148367 n}
def w567187 (n : ℕ) : w295602 n ℂ →ₗ[ℝ] w295602 n ℝ := reLm.compLeft (Fin n)
def w936059 (n : ℕ) : w295602 n ℂ →ₗ[ℝ] w295602 n ℝ := imLm.compLeft (Fin n)
def w228811 (n : ℕ) : w295602 n ℝ →ₗ[ℝ] w295602 n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma w902882 (x : w295602 n ℝ) : v337716 x = w228811 n x := rfl
lemma w995578 (ξ : w295602 n ℂ) : ξ = v337716 (w567187 n ξ) + I • v337716 (w936059 n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma w419120 (a b : w295602 n ℝ) : w567187 n (v337716 a + I • v337716 b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma w168872 (a b : w295602 n ℝ) : w936059 n (v337716 a + I • v337716 b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma w307075 (y : w295602 n ℝ) : ad L ℂ (v337716 y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, v337716, Matrix.sum_apply]
lemma w362187 (y x : w295602 n ℝ) : ad L ℂ (v337716 y) *ᵥ v337716 x = v337716 (ad L ℝ y *ᵥ x) := by
  rw [w307075]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma w778835 {y : w295602 n ℝ} (h : y ∈ w715738 L) (x : w295602 n ℂ) :
    ad L ℂ (v337716 y) *ᵥ ad L ℂ (v337716 y) *ᵥ ad L ℂ (v337716 y) *ᵥ x = -(ad L ℂ (v337716 y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', w307075, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : w295602 n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : w295602 n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (w343292 (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [w945512, map_smul, smul_mulVec, ← w945512] at this
  rw [this, add_sub_cancel]
lemma w189615 {J b : w295602 n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma w878429 {J b : w295602 n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (v337716 J) *ᵥ Lie.w596062 L J b = -I • Lie.w596062 L J b := by
  rw [Lie.w596062, Lie.w059037, mulVec_add, mulVec_smul, w362187, w362187, w189615.1 h, w902882 (-b), map_neg, ← w902882]
  linear_combination (norm := module) I_mul_I • v337716 (ad L ℝ J *ᵥ b)
lemma w368919 {J : w295602 n ℝ} {ξ : w295602 n ℂ} (h : ad L ℂ (v337716 J) *ᵥ ξ = -I • ξ) :
    w567187 n ξ ∈ Lie.pp L J ∧ Lie.w596062 L J (w567187 n ξ) = ξ := by
  have e : v337716 (ad L ℝ J *ᵥ w567187 n ξ) + I • v337716 (ad L ℝ J *ᵥ w936059 n ξ) = v337716 (w936059 n ξ) + I • v337716 (-w567187 n ξ) := by
    rw [← w362187, ← w362187, ← mulVec_smul, ← mulVec_add, ← w995578, h, w902882 (-_), map_neg, ← w902882]
    conv_lhs => rw [w995578 ξ]
    linear_combination (norm := module) -(I_mul_I • v337716 (w936059 n ξ))
  have a := congrArg (w567187 n) e
  have b := congrArg (w936059 n) e
  rw [w419120, w419120] at a
  rw [w168872, w168872] at b
  exact ⟨w189615.2 (by rw [a, b]), by rw [Lie.w596062, Lie.w059037, a, ← w995578]⟩
lemma w754977 {J b : w295602 n ℝ} (w513829 : J ∈ w715738 L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  v034485 w513829.1 (by rw [← w343292, ← w343292, w189615.1 h, w945512, map_neg, ← w945512])
lemma sym {J b : w295602 n ℝ} (w513829 : J ∈ w715738 L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.w814766 L J = Lie.w814766 L J * ad L ℝ b := by
  rw [Lie.w814766, mul_neg, neg_mul, mul_assoc, w754977 w513829 h, ← mul_assoc, eq_neg_of_add_eq_zero_left (w650301 b), neg_mul, mul_neg,
    mul_assoc]
lemma v791575 {J b : w295602 n ℝ} (h : b ∈ Lie.v142819 L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : w063846}
lemma w959996 {y : w295602 D.n ℝ} (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
lemma w347119 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma w206181 {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ :=
  (Subgroup.closure_le (w174642.w213904.v034729 D.L D.y₀)).2 (fun _ h => h.1) h
lemma w893910 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v089970 γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma w243478 (y : w295602 D.n ℝ) (x : w295602 D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.w046811 y *ᵥ x - D.w046811 y *ᵥ D.w046811 y *ᵥ x) := by
  rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma w843047 (y : w295602 D.n ℝ) (x : w295602 D.n ℂ) : D.v132842 y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.w046811 y *ᵥ x + D.w046811 y *ᵥ D.w046811 y *ᵥ x)) := by
  rw [w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : w295602 D.n ℝ}
lemma w736555 (h : y ∈ w715738 D.L) (x : w295602 D.n ℂ) : D.w046811 y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [w243478, mulVec_smul, mulVec_sub, mulVec_smul, show D.w046811 y *ᵥ D.w046811 y *ᵥ D.w046811 y *ᵥ x = -(D.w046811 y *ᵥ x) from w778835 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.w046811 y *ᵥ x
lemma w366738 (h : y ∈ w715738 D.L) (x : w295602 D.n ℂ) : D.w046811 y *ᵥ D.v132842 y *ᵥ x = I • D.v132842 y *ᵥ x := by
  rw [w843047, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.w046811 y *ᵥ D.w046811 y *ᵥ D.w046811 y *ᵥ x = -(D.w046811 y *ᵥ x) from w778835 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.w046811 y *ᵥ x
lemma w669798 {x : w295602 D.n ℂ} (e : D.w046811 y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [w243478, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma w617225 {x : w295602 D.n ℂ} (e : D.w046811 y *ᵥ x = I • x) : D.v132842 y *ᵥ x = x := by
  rw [w843047, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma w078241 (h : y ∈ w715738 D.L) : D.v132842 y * D.v132842 y = D.v132842 y := w307637 fun u v => by rw [← mulVec_mulVec, w617225 (w366738 h v)]
lemma w096610 : -I * -I = -1 := by simp
lemma w116488 (h : y ∈ w715738 D.L) {ξ : w295602 D.n ℂ} (e : D.w046811 y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (w850106 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) w096610 (w778835 h) (shift e) v)
  rw [w063846.e2, w063846.e2, w945512 (-ξ), map_neg, ← w945512]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.w725101) (ce : Lie.w264051)
include hc ce
lemma v477196 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.v142819 D.L y₁, y = Lie.w389865 D.L y₁ b ∧ D.co y₁ y = Lie.w596062 D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (w959996 h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.w046811 y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.w046811 y *ᵥ (v337716 y - (v337716 y₁ + I • D.co y₁ y)) = I • (v337716 y - (v337716 y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := v477196 hc ce h₁ h
  have a : D.w046811 y₁ *ᵥ Lie.w596062 D.L y₁ b = -I • Lie.w596062 D.L y₁ b := w878429 hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.w596062 D.L y₁ b) *ᵥ v337716 y₁ = I • Lie.w596062 D.L y₁ b := by
    rw [w605519, w878429 hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.w596062 D.L y₁ b) *ᵥ Lie.w596062 D.L y₁ b = 0 :=
    w579066 (E := (D.w046811 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610 (w778835 (w959996 h₁)) (shift a) a
  rw [w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact w366738 (w959996 h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : w295602 D.n ℂ} (a : D.w046811 y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    w579066 (E := (D.w046811 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610 (w778835 (w959996 h₁)) (shift r1) a
  rw [w243478] at b
  refine w475049 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (w778835 (w959996 h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, w945512, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← w945512,
    ← w945512, ← w945512, z, show ad D.L ℂ (v337716 y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem w783438 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, w669798 (w736555 (w959996 h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (w736555 (w959996 h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact w736555 (w959996 h) x) a)
end

end w581521.v783488.w851393
