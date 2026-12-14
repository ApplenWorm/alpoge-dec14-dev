import P.M35278

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex
open w581521.v783488.w851393 (w243478 w843047 w736555 w366738 w669798 w617225)
variable {D : w063846} {N : ℕ}

abbrev w988684 (D : w063846) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev w779472 (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem w456038 : w825663 D.L ℂ * (w825663 D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (w084195 D.mem).isUnit
theorem w475049 : (w825663 D.L ℂ)⁻¹ * w825663 D.L ℂ = 1 := nonsing_inv_mul _ (w084195 D.mem).isUnit
theorem w433438 {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem v345744 {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem v585129 {M : w427199 N ℝ} (h : M.PosDef) {x : w295602 N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : w988684 D (Fin N))
def v665522 : w988684 D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : w988684 D (w779472 N) := fromCols (fromCols s τ) (v665522 s τ)
def R' : w988684 D (w779472 N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((v665522 s τ).submatrix id Prod.swap)
def S' : w427199 D.n ℂ := R s τ * ((R' s τ)ᵀ * w825663 D.L ℂ)
variable {s τ} {z z' e : w427199 D.n ℂ}
theorem w035401 (M : w988684 D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem w102390 (h : w954675 D.L z) : v665522 (z * s) (z * τ) = z * v665522 s τ :=
  Matrix.ext fun i p => (congrFun (h.w059037 (τᵀ p.1) (sᵀ p.2)) i).symm
theorem w630070 (h : w954675 D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, w102390 h, w035401, Matrix.mul_smul, and_self]
theorem w120688 (h : w954675 D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.w825663 u
  simp only [S', w630070 h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem w288242 : eᵀ * w825663 D.L ℂ = w825663 D.L ℂ * e := w307637 fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => w307637 fun p q => by
    rw [w605519, mulVec_mulVec, ← c, ← mulVec_mulVec, w605519, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, w891079, w891079, a, a, c, mul_assoc]
theorem w112109 (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * w825663 D.L ℂ * e = 0 := by
  have m : e * v665522 s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← v345744, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← w288242 c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, w035401, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem w785537 (w253539 : e * D.w046811 D.y₀ = 0) {r : w427199 D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * w825663 D.L ℂ * z = w825663 D.L ℂ)
    (w337609 : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : w427199 D.n ℂ, D.w046811 D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have w880167 : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have w846178 : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * w825663 D.L ℂ * P = 0 := by
      have : Pᴴ * w825663 D.L ℂ * z = Pᴴ * w825663 D.L ℂ := by
        conv_lhs => rw [← w880167, conjTranspose_mul, w846178, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.w569409 D.y₀).map ofReal = -(w825663 D.L ℂ * (1 + (2 : ℂ) • D.w046811 D.y₀ ^ 2)) := by
      rw [w063846.w046811, w108612, w325980, two_smul, w063846.w569409, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have w105579 : Pᴴ * ((D.w569409 D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (v585129 (x := Pᵀ j) D.mem.2 (congrFun (congrFun w105579 j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, w337609, one_mul, mul_one]
  have a0 : D.w046811 D.y₀ * e = 0 := (c _).symm.trans w253539
  have := st e (by rw [cm, w433438 a0, zero_mul]) (st _ (by rw [cm, w433438 cm, mul_assoc, w433438 a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : w240050.w151962 D) {J J' : w427199 K.N ℂ}
def f670928 : w988684 D (Fin K.N) := (w825663 D.L ℂ)⁻¹ * K.Aᵀ
theorem w958124 : (f670928 K)ᵀ * w825663 D.L ℂ = K.A := by
  rw [f670928, transpose_mul, transpose_nonsing_inv, w804354, Matrix.mul_assoc, w475049, Matrix.mul_one, transpose_transpose]
theorem w798321 : K.A * D.pm D.y₀ = K.A := by rw [← K.w085426.2, w433438 K.w085426.1, Matrix.one_mul]
theorem w962810 : (D.pm D.y₀)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * D.v132842 D.y₀ := by
  have := congrArg transpose (w240050.w298079.w597808 (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, w804354, transpose_transpose] at this; exact this.symm
theorem w072960 : f670928 K * (K.Bᵀ * w825663 D.L ℂ) = D.v132842 D.y₀ := by
  rw [f670928, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.w085426.2, w962810, w433438 w475049, Matrix.one_mul]
theorem w867822 : K.Bᵀ * w825663 D.L ℂ * f670928 K = 1 := by
  rw [f670928, Matrix.mul_assoc, w433438 w456038, Matrix.one_mul, ← transpose_mul, K.w085426.1, transpose_one]
theorem w463907 : D.v132842 D.y₀ * f670928 K = f670928 K := by rw [← w072960 K, Matrix.mul_assoc, w867822, Matrix.mul_one]
theorem w118095 (u : Fin K.N → ℂ) : D.w046811 D.y₀ *ᵥ f670928 K *ᵥ u = I • f670928 K *ᵥ u := by
  rw [← w463907, ← mulVec_mulVec]; exact w366738 D.mem _
theorem w085891 (u : Fin K.N → ℂ) : D.w046811 D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact w736555 D.mem _
theorem w925000 {x : w295602 D.n ℂ} (h : D.w046811 D.y₀ *ᵥ D.w046811 D.y₀ *ᵥ x = I • D.w046811 D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← w798321, ← mulVec_mulVec, w243478, h, sub_self, smul_zero, mulVec_zero]
theorem w854736 : K.A * R (f670928 K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (f670928 K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (w925000 K (x := f670928 K *ᵥ J j) (by
    rw [w118095, mulVec_smul, w118095])) i
  have m : K.A * v665522 (f670928 K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (w925000 K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ f670928 K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ f670928 K *ᵥ J p.2) (w343292 (L := D.L) (v337716 D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← w063846.w046811.eq_1, w085891, w758509, sub_mulVec, ← mulVec_mulVec, w118095, mulVec_smul, smul_mulVec, neg_smul, w846479,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, w433438 K.w085426.1, Matrix.one_mul]
theorem w227711 (x : w295602 D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ w825663 D.L ℂ *ᵥ (v665522 (f670928 K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ w825663 D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ f670928 K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← w519622, w605519, neg_dotProduct, neg_neg, w198395, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← w958124, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem w777358 : ∑ i, (v665522 (f670928 K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • v337716 D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← w475049, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.w046811 D.y₀ * D.w046811 D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(w825663 D.L ℂ * (ad D.L ℂ u * (w825663 D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← w003932, mul_assoc, w456038, mul_one]
    have := trace_transpose (D.w046811 D.y₀ * D.w046811 D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, w063846.w046811, a, neg_mul, mul_neg, neg_neg, mul_assoc, w433438 w475049, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, w475049, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, w198395, w891079]
  simp only [w227711]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, w433438 j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.w085426.2, w063846.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, w063846.w046811]
  simp only [smul_eq_mul]; ring
theorem w790481 : S' (f670928 K * Jᵀ) (K.B * J') = (w825663 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.v132842 D.y₀) := by
  have m : w825663 D.L ℂ * (v665522 (f670928 K * Jᵀ) (K.B * J') * (((v665522 (f670928 K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * w825663 D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (w825663 D.L ℂ * v665522 (f670928 K * Jᵀ) (K.B * J') : w988684 D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← w227711, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← w804354, ← transpose_mul, w035401]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.w085426.2]
    simp only [Matrix.mul_assoc, w433438 j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, w433438 w475049, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, w433438 t, w433438 j,
    Matrix.one_mul, w072960, w958124, K.w085426.2]
  module
omit j

structure w698470 (e Ψ : w427199 D.n ℂ) : Prop where
  w221971 : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  w253539 : e * D.w046811 D.y₀ = 0
  w603763 : Ψ * ((w825663 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.v132842 D.y₀)) = 1
structure w300491 (e g g' : w427199 D.n ℂ) (J J' : w427199 N ℂ) : Prop where
  hm : w954675 D.L g
  gg : g * g' = 1
  w403562 : J' * J = 1
  eg : e * g = e ∧ g * e = e
def w354531 (e g : w427199 D.n ℂ) (J J' : w427199 K.N ℂ) : w988684 D (w779472 K.N ⊕ Fin D.n) := fromCols (R (g * (f670928 K * Jᵀ)) (g * (K.B * J'))) e
def w401805 (e Ψ g g' : w427199 D.n ℂ) (J J' : w427199 K.N ℂ) : Matrix (w779472 K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (f670928 K * Jᵀ)) (g * (K.B * J')))ᵀ * w825663 D.L ℂ * (g * Ψ * g')) e
def v195999 : Matrix (w779472 K.N ⊕ Fin D.n) (w779472 K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def v532899 : Matrix (w779472 K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * w825663 D.L ℂ) 0) 0) 0
theorem w568725 : v532899 K * D.v132842 D.y₀ = v532899 K := by
  simp only [v532899, fromRows_mul, Matrix.zero_mul, ← w072960 K, w433438 (w867822 K), Matrix.one_mul]

end w399838.v999912.w387038
