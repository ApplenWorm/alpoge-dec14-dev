import P.M33250
import P.M85116
import P.M24410
import P.M60933
import P.M40807

noncomputable section

open MvPolynomial w439130.V.w052580
open scoped Matrix

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem w596624 (w686387 : w889430) (hS : w192698 Y₀ Y g d n b₀) (D : w001041 Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (w860779 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : w911593 (k := k) Y.x C₀.w715738) (y : v506607 (Y.M + 1)) (hy : y ∈ C₀.w715738) :
    (∀ c, C₀.v864413 y (v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, v279246 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      v279246 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.v864413 y V → ∃ c, v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, w547309, hind⟩ := w576356 hS D hcone hb
  have htan : ∀ c, C₀.v864413 y (v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    w324063 C₀ G hG w860779 hcone D.w051546 D.w157659
  have w103385 : ∀ c, v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [v279246, w288546, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w070237 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, w288546, hθ]
  have w638061 : ∀ c, v279246 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← w070237]
    funext a
    simp [v279246, Matrix.vecMul, dotProduct]
  have w908846 : ∀ i : Fin (n + 1),
      ∃ c, v279246 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := w994286 hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [w103385, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [w070237]
    exact w486297 A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [w638061] at hc
    have h0 := w218148 hQ (pow_ne_zero _ hb) hc
    rw [w103385, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := w994286 hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [w103385, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.w473216]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        w547309, he]
      field_simp
    · rw [w638061, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.w473216
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        w288546, hu, he]
      field_simp
  · obtain ⟨-, -, w005232⟩ := w686387 _ _ C₀
    obtain ⟨-, ⟨V₀, w846249⟩, w477261, -⟩ := w005232 y hy
    have w448513 : ∀ i, C₀.v864413 y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := w908846 i
      rw [← hc]
      exact htan c
    have key := w475869 (T := C₀.v864413 y)
      ⟨_, w846249.2.1, w846249.2.2⟩ (fun B w618193 hBi V hV => w477261 B ⟨hy, w618193, hBi⟩ V hV) w448513
    simp only [w288546]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [w103385, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := w994286 hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [w103385, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end w439130.w772194.v795747.w337283
