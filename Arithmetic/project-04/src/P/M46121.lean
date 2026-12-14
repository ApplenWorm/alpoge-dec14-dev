import P.M92971
import P.M01073
import P.M14619
import P.M04486
set_option autoImplicit false

noncomputable section
namespace w930540
open w744256 w077334.w618655 Height MvPolynomial
namespace w384056
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem w132496 (h : v992012 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * w382937 w v ^ g :=
  (w501216 w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (w560330 w v) h.1)
    (pow_nonneg (zero_le_one.trans (w560330 w v)) _) (by positivity))
theorem w973498 (n : IsNonarchimedean v) (h : v992012 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ w382937 w v ^ g :=
  (w206100 w v n P).trans (pow_le_pow_right₀ (w560330 w v) h.1)
end
variable (K : w955610.v896959) {κ : Type} [Fintype κ]
theorem w383873 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem w208103 : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem w269440 {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    v154339 a ≤ k + e * ∑ l, v154339 (w l) := by
  simp only [w570065.w894305 K]
  rw [← Finset.sum_div, div_le_iff₀ (w383873 K), add_mul, mul_assoc, div_mul_cancel₀ _ (w383873 K).ne', ← w208103]
  exact h
theorem add (a b : K.F) : v154339 (a + b : K.F) ≤ v154339 a + v154339 b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (w383873 K).le
  rw [add_div, add_div, ← w570065.w894305 K, ← w570065.w894305 K, ← w570065.w894305 K, w208103, mul_div_cancel_left₀ _ (w383873 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem v159054 (w : κ → K.F) : (aeval fun l => (w l : w340002) : MvPolynomial κ ℤ →ₐ[ℤ] w340002).toRingHom =
    (algebraMap K.F w340002).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : w340002)) l).trans (congrArg (algebraMap K.F w340002) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : w340002) (w : κ → w340002) : ∃ (K : w955610.v896959) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : w340002) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, w955610.v896959.w551681 (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, w955610.v896959.w551681 (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end w384056
open w384056
theorem w514559 : w527224 := by
  refine ⟨fun a b => ⟨w955610.w663510 _, ?_, w570065.w221347 a b, w570065.w245741 a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact w384056.add (.gen ![a, b]) ⟨a, w955610.v896959.w551681 ![a, b] 0⟩ ⟨b, w955610.v896959.w551681 ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := w384056.lift 0 w
    have := w269440 K (v233583 w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (w132496 w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (w560330 w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (w973498 w v n hP) (one_le_pow₀ (w560330 w v)))
    exact (congrArg v154339 (RingHom.congr_fun (w384056.v159054 K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := w384056.lift a w
    rw [w384056.v159054 K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F w340002)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := w269440 K (v233583 w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine v485831 v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (w223394 v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact w132496 w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (v485831 v pa le_rfl (fun i => ?_) fun f C c h => (w584844 v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact w973498 w v n (hP.2 i))
    have s : 0 ≤ ∑ l, v154339 (w l) := Finset.sum_nonneg fun l _ => w955610.w663510 _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end w930540
