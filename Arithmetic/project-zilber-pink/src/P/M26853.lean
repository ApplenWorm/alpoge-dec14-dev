import P.M39358

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex
variable {D : w063846} (K : w240050.w151962 D) {e Ψ g g' g₂ g₂' z z' : w427199 D.n ℂ} {J J' J₂ w426446 : w427199 K.N ℂ} (m : w698470 e Ψ) (p : w300491 e g g' J J')
include m
omit K in
theorem w698470.pp : e * D.v132842 D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.w046811 D.y₀ * e = 0 := (m.c _).symm.trans m.w253539
  simp only [w063846.v132842, w063846.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, w433438 m.w253539, m.w253539, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem w698470.f670928 : e * f670928 K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← w463907, w433438 m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, w433438 m.pp.2.1, Matrix.zero_mul],
    by rw [← w798321, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem w698470.e2 {x : w295602 D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := w307637 fun u v => by
    rw [← mulVec_mulVec, w605519, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [w063846.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, w433438 a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem w316332 : e * R (g * (f670928 K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (f670928 K * Jᵀ)) (g * (K.B * J')))ᵀ * w825663 D.L ℂ * e = 0 :=
  w112109 m.c (by rw [w433438 p.eg.1, w433438 (m.f670928 K).1, Matrix.zero_mul]) (by rw [w433438 p.eg.1, w433438 (m.f670928 K).2.1, Matrix.zero_mul])
theorem v458770 : let S := S' (g * (f670928 K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (w433438 (w316332 K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(w316332 K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, w120688 p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, w790481 K p.w403562,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, w433438 u, one_mul, w433438 m.w603763, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.w221971, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.w221971, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem v122109 : w354531 K e g J J' * w401805 K e Ψ g g' J J' = 1 := by
  rw [w354531, w401805, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.w221971]
  exact (congrArg (· + e) (v458770 K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : w300491 e g₂ g₂' J₂ w426446) (h : w954675 D.L z) (u : z * z' = 1) (hs : g₂ * (f670928 K * J₂ᵀ) = z * (g * (f670928 K * Jᵀ)))
    (hy : g₂ *ᵥ v337716 D.y₀ = z *ᵥ g *ᵥ v337716 D.y₀) : e * z = z * e ∧ w354531 K e g₂ J₂ w426446 = (z * (1 - e) + e) * w354531 K e g J J' ∧
      w401805 K e Ψ g₂ g₂' J₂ w426446 * (z * (1 - e) + e) = w401805 K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * w825663 D.L ℂ * (z * (1 - e) + e) = w825663 D.L ℂ := by
  have w188269 := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * w426446) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have w450000 : w954675 D.L k := hk ▸ (q.hm.v308409 q.gg).mul (h.mul p.hm)
    have w219224 := w450000.w825663 (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, w433438 p.gg, w433438 u, one_mul, w188269])
    have w488808 : k * D.w046811 D.y₀ = D.w046811 D.y₀ * k := by
      have := w450000 (v337716 D.y₀)
      rwa [show k *ᵥ v337716 D.y₀ = v337716 D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, w188269, one_mulVec]] at this
    have w374330 : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [w063846.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, w433438 w488808, w488808]
    have w076561 : f670928 K * J₂ᵀ = k * (f670928 K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, w433438 w188269, Matrix.one_mul]
    have w075445 : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (w825663 D.L ℂ * k)) w076561
      rw [mul_assoc] at w219224
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, w219224, w433438 (w958124 K), w958124] using this
    have ak' : K.A * k = w426446 * (J * K.A) := by rw [← w075445, w433438 q.w403562, Matrix.one_mul]
    have : k * (K.B * J') = K.B * w426446 := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, w433438 w374330, ← K.w085426.2]
      simp only [Matrix.mul_assoc, w433438 ak', w433438 K.w085426.1, Matrix.one_mul, mul_eq_one_comm.1 p.w403562, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, w433438 q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, w560602, w531508, w142267⟩ := v458770 K m p
  obtain ⟨w747348, w583709, w462446, w810668, w623347, w355749⟩ := v458770 K m q
  obtain ⟨c1, c2⟩ := w316332 K m p
  have w915672 := (w316332 K m q).2
  rw [w354531, w401805, w354531, w401805]
  rw [hs, ht] at w747348 w583709 w623347 w355749 w915672 ⊢
  have s := w120688 (s := g * (f670928 K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (f670928 K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (f670928 K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← w531508, w433438 s.symm, mul_assoc, w433438 w747348, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← w355749, mul_assoc, w433438 s, mul_assoc, a2, mul_zero, mul_zero]
  have w337609 : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have w621253 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.w221971, sub_self]
  have w733844 : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, w337609, mul_one, one_mul]
  have w776711 := h.w825663 u
  have w785716 : (1 - e)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, w288242 m.c, mul_sub, one_mul, mul_one]
  refine ⟨w337609, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (w630070 h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, w621253, mul_zero, zero_add, m.w221971]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← w531508, w433438 s.symm, mul_assoc, w433438 w355749, ← mul_assoc, ← w733844, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.w221971, Matrix.mul_assoc _ σ₂, mul_add, t, w810668, Matrix.mul_add, w915672, add_zero, (w630070 h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), w433438 w776711, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * w825663 D.L ℂ * e = 0 := by rw [w733844, transpose_mul, mul_assoc, mul_assoc, w433438 w785716, mul_assoc, w621253, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, w288242 m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.w221971, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), w433438 w776711, w433438 w785716, mul_assoc, mul_sub (1 - e), w621253, add_zero, ← mul_add]
    simp
theorem v687841 (v : w295602 D.n ℂ) : ((∃ u, g *ᵥ f670928 K *ᵥ u = v) ↔ ∃ u, (w354531 K e g J J' * v532899 K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (w354531 K e g J J' * v195999 K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : w354531 K e g J J' * v532899 K = g * (f670928 K * (Jᵀ * (K.Bᵀ * w825663 D.L ℂ))) := by
    simp only [w354531, R, v532899, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * w354531 K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [w354531, (w630070 p.hm).1, mul_fromCols, w433438 u, Matrix.one_mul, mul_fromCols, w854736, ← p.eg.2, w433438 u, one_mul, (m.f670928 K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨f670928 K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨w401805 K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (f670928 K), w867822, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.w403562, transpose_one, one_mulVec]
  · have o : w354531 K e g J J' *ᵥ w401805 K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, v122109 K m p, one_mulVec]
    generalize w401805 K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.w403562, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [v195999, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [v195999, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end w399838.v999912.w387038
