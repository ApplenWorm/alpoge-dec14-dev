import P.M15044
import P.M52178

namespace w439130.w534333
open NumberField Module MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580

def w484235 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.v777681),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      (∀ i, w913216 g w (f i)) → w736076 k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        w618655.v992012 (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.w884527 x → aeval x Ψ = 0

namespace w484235

theorem v583550 {k : Type} [Field k] (V : w475708 k) (Q : MvPolynomial (Fin (V.M + 1)) k) :
    Q ∈ V.ideal ↔ aeval V.v724479 Q = 0 := by
  have h : aeval V.v724479 Q = algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal Q) := by
    let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.w045115 :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.w045115).comp
        (Ideal.Quotient.mkₐ k V.ideal)
    have h1 : φ (aeval X Q) = aeval (fun i => φ (X i)) Q := by
      rw [MvPolynomial.comp_aeval_apply]
    rw [aeval_X_left_apply] at h1
    exact h1.symm
  rw [h, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem w323265 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra ℚ K] (φ : K →+* L)
    {M n e : ℕ} {b : Fin (M + 1)} {T : Fin n → Fin (M + 1)} {x : Fin (M + 1) → L} (hx : x b ≠ 0) {t : Fin n → K}
    (ht : AlgebraicIndependent ℚ t) (hφ : ∀ l, φ (t l) = x (T l) / x b) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0)
    {Ψ : MvPolynomial (Fin (M + 1)) ℤ} (hΨ : aeval x Ψ = x b ^ e * aeval (fun l => x (T l) / x b) H) :
    aeval x (MvPolynomial.map (Int.castRingHom k) Ψ) ≠ 0 := by
  rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, hΨ]
  refine mul_ne_zero (pow_ne_zero _ hx) fun h0 => hH ?_
  have h1 : φ.toIntAlgHom (aeval t H) = aeval (fun l => φ.toIntAlgHom (t l)) H := by
    rw [MvPolynomial.comp_aeval_apply]
  have h2 : (fun l => φ.toIntAlgHom (t l)) = fun l => x (T l) / x b := funext hφ
  rw [h2, h0] at h1
  have h3 : aeval t (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact φ.injective (h1.trans (map_zero φ).symm)
  refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
  rw [algebraicIndependent_iff.1 ht _ h3, map_zero]

theorem w838940 {F : Type} [Field F] [NumberField F] {M : ℕ} (x : Fin (M + 1) → F) (i b : Fin (M + 1)) :
    Height.logHeight₁ (x i / x b) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![x i, x b] = x ∘ ![i, b] := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem w682944 {F : Type} [Field F] [NumberField F] {D : ℕ} (hD : (discr F).natAbs ≤ D) :
    0 ≤ 1 + Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ ((Nat.log 2 D + 2 : ℕ) : ℝ) := by
  have h0 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : (0 : ℝ) < (discr F).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have h1 : ((discr F).natAbs : ℝ) ≤ 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast hD.trans (Nat.lt_pow_succ_log_self (by norm_num) D).le
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_pow] at h2
  have h3 : ((Nat.log 2 D + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 D + 1 : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _)
  rw [h0]
  refine ⟨add_nonneg zero_le_one (Real.log_natCast_nonneg _), ?_⟩
  push_cast at h2 h3 ⊢
  linarith

end w484235

theorem w069725 {G : ℕ → ℕ} (hG : Monotone G) (h : w052580.w513902 G) : w484235 G := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 hn d D
  obtain ⟨H, Ψ, e, hH, hhom, hsize, w000881, w579418⟩ :=
    w847241.w077255 V.M n (G g) d (d * G (g + d) * (Nat.log 2 D + 2)) b T hn
  have hT : Function.Injective T := fun i j hij => ht.injective (congrArg (fun a => w (some a)) hij)
  have w715728 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  refine ⟨Ψ, e + 1, hhom, hsize.mono (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right (by omega) (by omega))) _), ?_, fun F _ _ _ hd hD x hx => ?_⟩
  · have hcb : V.v724479 b ≠ 0 := fun h0 => hb ((w484235.v583550 V (X b)).2 (by rw [aeval_X]; exact h0))
    rw [w484235.v583550]
    exact w484235.w323265 V.v777681.val.toRingHom hcb ht (fun _ => rfl) hH
      ((w000881 V.w045115 V.v724479).2 hcb)
  · by_cases hxb : x b = 0
    · exact (w000881 F x).1 hxb
    rw [(w000881 F x).2 hxb]
    refine mul_eq_zero_of_right _ (w579418 F hd _ ?_)
    refine (h g k θ V b hb n m T f hθ hg ht hw hf w619423 F x hx hxb).imp id fun hC => ?_
    have hr : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀' hr] at hC
    obtain ⟨h0, h1⟩ := w484235.w682944 hD
    refine (w484235.w838940 x _ b).trans (hC.trans ?_)
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul (Nat.cast_le.2 hd) (mul_le_mul (Nat.cast_le.2 (hG (Nat.add_le_add_left hd g))) h1 h0
      (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) h0) (Nat.cast_nonneg _)

theorem w800559 : w484235 fun g => ack 17 (g + 5) :=
  w069725 (fun _ _ h => ack_mono_right 17 (Nat.add_le_add_right h 5)) w805179

end w439130.w534333
