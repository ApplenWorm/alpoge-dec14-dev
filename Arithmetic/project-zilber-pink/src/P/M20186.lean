import P.M47845
import P.M47911
import P.M05261

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.P
open Matrix Complex w174642.B w174642.w942788
open w581521.N (v298013 w165337 w722121 w781405)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem w433438 (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def v879687 (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem w942315 (h : P * P = P) (M N : Matrix κ κ ℂ) : v879687 P (M * P * N) = v879687 P M * v879687 P N := by
  simp only [v879687, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, w433438 h, mul_one, one_mul]
  abel
theorem w195088 (h : P * M * P = P * N * P) : v879687 P M = v879687 P N := by rw [v879687, h, v879687]
theorem w961827 (h : P * M * P = P) : v879687 P M = 1 := by rw [v879687, h, add_sub_cancel]
theorem v407508 (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure w737117 (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem w737117.det (h : w737117 P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (v879687 P (g' * M * g)).det = (v879687 P (g' * g)).det * (v879687 Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : v879687 P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [v879687, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : v879687 Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, v879687, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← w942315 h.p]
  refine congrArg _ (w195088 ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem w737117.v308409 (h : w737117 P Q g) (e : P * g' * Q = P * g') : v879687 P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [v879687, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem w737117.v179057 (h : w737117 P Q g) (e : P * g' * Q = P * g') :
    (v879687 P (g' * g)).det • Q = g * (adjugate (v879687 P (g' * g)) * (P * g')) := by
  have := h.v308409 e
  generalize v879687 P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : w063846} {x y y' : w295602 D.n ℝ} {g g' : w427199 D.n ℂ}

theorem w307075 (y : w295602 D.n ℝ) : D.w046811 y = w871141 (ad D.L ℝ y) := by
  ext p q; simp [w063846.w046811, v337716, ad, Matrix.sum_apply]
theorem w577540 (y : w295602 D.n ℝ) : D.v132842 y = v780494 (D.w046811 y) := by rw [w063846.v132842, v780494, sq]; module
theorem v749107 (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w350410 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem w246440 (h : y ∈ D.X) : D.w046811 y ^ 3 = -D.w046811 y := by rw [w307075]; exact w778835 (v749107 h)
theorem w400558 (h : y ∈ D.X) : D.w046811 y * D.v132842 y = I • D.v132842 y := by rw [w577540]; exact w950665 (w246440 h)
theorem w094137 (h : y ∈ D.X) : D.v132842 y * D.w046811 y = I • D.v132842 y := by
  rw [← w400558 h, w577540, v780494]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem w508127 {W : w427199 D.n ℂ} (e : D.w046811 y * W = I • W) : D.v132842 y * W = W := by rw [w577540]; exact w051792 e
theorem w529629 (h : y ∈ D.X) : D.v132842 y * D.v132842 y = D.v132842 y := w508127 (w400558 h)
theorem w085426 (h : y ∈ D.X) {w : w295602 D.n ℂ} (e : D.w046811 y *ᵥ w = I • w) : ad D.L ℂ w * D.v132842 y = 0 := v407508 (w246440 h) (Or.inl (by
  have := w343292 (L := D.L) (v337716 y) w
  rw [← w063846.w046811, e, w945512, map_smul, ← w945512] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, w400558 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem w925231 (h : y ∈ D.X) {w : w295602 D.n ℂ} (e : D.pm y *ᵥ w = w) : D.v132842 y * D.e2 w = D.v132842 y := by
  have c := w246440 h
  rw [pow_three] at c
  have a : D.w046811 y * D.pm y = -I • D.pm y := by
    simp only [w063846.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := w343292 (L := D.L) (v337716 y) w
  rw [← w063846.w046811, show D.w046811 y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], w945512, map_smul, ← w945512] at this
  have z : D.v132842 y * ad D.L ℂ w = 0 := v407508 (w246440 h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, w094137 h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [w063846.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem v481252 (hx : x ∈ D.X) (a : v298013 D g) (t : w165337 D g x y) : w737117 (D.v132842 x) (D.v132842 y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.w046811 y = ad D.L ℂ (v337716 y - g *ᵥ v337716 x) + ad D.L ℂ (g *ᵥ v337716 x) := by
    rw [w945512, w945512, ← map_add, sub_add_cancel]; rfl
  generalize v337716 y - g *ᵥ v337716 x = w at e s
  have z := w085426 hy (w := w) (by rw [← e, mulVec_mulVec, w400558 hy, smul_mulVec])
  have b : D.w046811 x * (g⁻¹ * D.v132842 y) = I • (g⁻¹ * D.v132842 y) := by
    rw [← Matrix.mul_smul, ← w400558 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.w046811 x * _) a.1,
      ← mul_assoc g, w063846.w046811, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := w085426 hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, w529629 hx, w529629 hy, w508127 ?_, w508127 b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← w063846.w046811, w400558 hx,
    Matrix.mul_smul]

variable (D) in
def v201174 (M : w427199 D.n ℂ) : w427199 D.n ℂ := (w825663 D.L ℂ)⁻¹ * (Mᴴ * w825663 D.L ℂ)
theorem w450018 : IsUnit (w825663 D.L ℂ).det := (w084195 D.mem).isUnit
theorem w288762 (M N : w427199 D.n ℂ) : v201174 D (M * N) = v201174 D N * v201174 D M := by
  simp only [v201174, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ w450018]
theorem w423351 (M N : w427199 D.n ℂ) : v201174 D (M + N) = v201174 D M + v201174 D N := by simp only [v201174, conjTranspose_add, mul_add, add_mul]
theorem w503833 (c : ℂ) (M : w427199 D.n ℂ) : v201174 D (c • M) = star c • v201174 D M := by
  simp only [v201174, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem w149473 (M : w427199 D.n ℂ) : v201174 D (-M) = -v201174 D M := by simp only [v201174, conjTranspose_neg, mul_neg, neg_mul]
theorem w647321 : v201174 D 1 = 1 := by rw [v201174, conjTranspose_one, one_mul, nonsing_inv_mul _ w450018]
theorem w372316 (M : w427199 D.n ℂ) : ‖(v201174 D M).det‖ = ‖M.det‖ := by
  rw [v201174, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ w450018, mul_one, det_conjTranspose, norm_star]
theorem w583090 (Z : w295602 D.n ℂ) : v201174 D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [v201174, e, eq_neg_of_add_eq_zero_left (w650301 (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ w450018, w945512, w945512, map_neg]
theorem w011009 (y : w295602 D.n ℝ) : star (v337716 y) = v337716 y := funext fun _ => conj_ofReal _
theorem w985876 (y : w295602 D.n ℝ) : v201174 D (D.v132842 y) = D.v132842 y := by
  have e : v201174 D (D.w046811 y) = -D.w046811 y := by rw [w063846.w046811, w583090, w011009, w945512, map_neg, w945512]
  simp [w063846.v132842, sq, w149473, w503833, w423351, w288762, e]
theorem w119034 (Z : w295602 D.n ℂ) : v201174 D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [w063846.e2, sq, w423351, w503833, w288762, w647321, w583090, star_inv₀, star_ofNat]
theorem w990299 (y : w295602 D.n ℝ) (M : w427199 D.n ℂ) : ‖(v879687 (D.v132842 y) (v201174 D M)).det‖ = ‖(v879687 (D.v132842 y) M).det‖ := by
  rw [← w372316 (v879687 _ M)]
  simp only [v879687, sub_eq_add_neg, w423351, w288762, w149473, w647321, w985876, mul_assoc]
theorem w737117.v201174 (h : w737117 (D.v132842 x) (D.v132842 y) g) : D.v132842 x * v201174 D g * D.v132842 y = D.v132842 x * v201174 D g := by
  simpa only [w288762, w985876] using congrArg (P.v201174 D) h.a

variable (D) in
abbrev E (y : w295602 D.n ℝ) : w427199 D.n ℂ := D.e2 (D.co D.y₀ y)
theorem w917342 (g : w427199 D.n ℂ) (y : w295602 D.n ℝ) : D.w825404 g y = (v879687 (D.v132842 D.y₀) (g * E D y)).det := by
  rw [v879687, ← mul_assoc]; rfl
theorem w156719 (y : w295602 D.n ℝ) : v376252 D y = ‖(v879687 (D.v132842 D.y₀) (v201174 D (E D y) * E D y)).det‖ := by
  rw [← w917342, w119034]; rfl
theorem w611667 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : v298013 D (v930430 D γ) ∧ v201174 D (v930430 D γ) * v930430 D γ = 1 ∧
    ∀ y ∈ D.X, w165337 D (v930430 D γ) y (v089970 γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (w619373 γ).1, w787498 h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [v201174, show (v930430 D γ)ᴴ = (w656176 ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (w924887 h)).trans (nonsing_inv_mul _ w450018)
  · rw [show v337716 (v089970 γ y) = v930430 D γ *ᵥ v337716 y from funext fun i => by simp [v337716, v089970, v930430, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : w722121) (w109143 : w781405)
include ch w109143
theorem w667821 (hy : y ∈ D.X) : v298013 D (E D y) ∧ w165337 D (E D y) D.y₀ y ∧ D.v132842 D.y₀ * E D y = D.v132842 D.y₀ :=
  have h := ((ch D).1 _ w350410).2 y hy
  ⟨(w109143 D).1 _ (((w109143 D).2.2 _ w350410).2.1 _ h.1), h.2.1, w925231 w350410 h.1⟩
theorem w171605 (hy : y ∈ D.X) : w737117 (D.v132842 D.y₀) (D.v132842 y) (E D y) := v481252 w350410 (w667821 ch w109143 hy).1 (w667821 ch w109143 hy).2.1
theorem w837989 (hy : y ∈ D.X) : D.v132842 D.y₀ * D.v132842 y = (E D y)⁻¹ * D.v132842 y := by
  rw [← (w171605 ch w109143 hy).b, ← w433438 (w667821 ch w109143 hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (w171605 ch w109143 hy).u]
theorem w055653 (hy : y ∈ D.X) (a : v298013 D g) (t : w165337 D g y y') :
    g * E D y * D.v132842 D.y₀ = E D y' * D.v132842 D.y₀ * (g * E D y) * D.v132842 D.y₀ := by
  have e : D.v132842 y' * (g * E D y * D.v132842 D.y₀) = g * E D y * D.v132842 D.y₀ := by
    rw [mul_assoc, ← (w171605 ch w109143 hy).a, ← mul_assoc g, w433438 (v481252 hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.v132842 D.y₀), mul_assoc (E D y'), w837989 ch w109143 t.1,
    mul_nonsing_inv_cancel_left _ _ (w171605 ch w109143 t.1).u]
theorem w984706 (hy : y ∈ D.X) (a : v298013 D g) (t : w165337 D g y y') (g' : w427199 D.n ℂ) :
    D.w825404 (g' * g) y = D.w825404 g' y' * D.w825404 g y := by
  rw [w917342, w917342, w917342, ← det_mul, ← w942315 (w529629 w350410)]
  refine congrArg _ (w195088 ?_)
  simpa only [mul_assoc] using congrArg (D.v132842 D.y₀ * g' * ·) (w055653 ch w109143 hy a t)
theorem w652340 (hy : y ∈ D.X) (a : v298013 D g) (t : w165337 D g y y') :
    ‖D.w825404 (v201174 D (E D y) * v201174 D g * g) y‖ = v376252 D y' * ‖D.w825404 g y‖ ^ 2 := by
  have e := congrArg (v201174 D) (w055653 ch w109143 hy a t)
  rw [w288762 _ (D.v132842 _), w288762 _ (D.v132842 _), w288762 (_ * D.v132842 _), w288762 _ (D.v132842 _), w985876] at e
  rw [w984706 ch w109143 hy a t, norm_mul, sq, ← mul_assoc, w156719, w917342 g y, w917342, ← w288762]
  congr 1
  rw [← w990299 _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← w942315 (w529629 w350410)]
  refine congrArg _ (congrArg _ (w195088 ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.v132842 D.y₀) e
theorem w681439 (hy : y ∈ D.X) : v376252 D y * ‖(v879687 (D.v132842 D.y₀) (D.v132842 y)).det‖ = 1 := by
  have e := congrArg (v201174 D) (w667821 ch w109143 hy).2.2
  have i := (w171605 ch w109143 hy).v308409 (w171605 ch w109143 hy).v201174
  rw [w288762, w985876] at e
  rw [← w837989 ch w109143 hy, v879687, add_mul, sub_mul, w433438 (w529629 w350410), one_mul, sub_self, add_zero, mul_assoc, w433438 (w529629 w350410)] at i
  rw [w156719, ← norm_mul, ← det_mul, ← w942315 (w529629 w350410), w961827, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.v132842 _), i, mul_assoc, e, w529629 w350410]
theorem w668820 (hy : y ∈ D.X) : 0 < v376252 D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((w681439 ch w109143 hy).trans_ne one_ne_zero))
theorem w896533 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) :
    v376252 D (v089970 γ y) * ‖D.w825404 (v930430 D γ) y‖ ^ 2 = v376252 D y := by
  rw [← w652340 ch w109143 hy (w611667 h).1 ((w611667 h).2.2 y hy), mul_assoc, (w611667 h).2.1, mul_one, w917342, w156719]

end w581521.w964983.P
