import P.M09587

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

private lemma w271601 {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma w438087 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (v : w877358 Ω)
    (a : w340002) : v.1 (algebraMap w340002 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma w950047 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra w340002 Ω] (v : w877358 Ω) (i : K →+* w340002) {t y : Ω} (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1)
    (P : (𝓞 K)[X][X]) : v.1 (v080867 ((algebraMap w340002 Ω).comp i) t y P) ≤ 1 :=
  w271601 v.1 _ (fun p => w271601 v.1 _
    (fun a => by simpa using w438087 v (i a)) ht p) hy P

private lemma w213768 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra w340002 Ω]
    (i : K →+* w340002) (t y : Ω) (P : (𝓞 K)[X]) :
    v080867 ((algebraMap w340002 Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [v080867, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma w932050 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) {v : w877358 Ω}
    {b : w340002} {e : ℕ} (w573381 : C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap w340002 Ω b) ≤ 1 := by
    rw [w573381.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (w438087 v b)

private lemma w233384 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) {v : w877358 Ω}
    {b : w340002} {e : ℕ} (w573381 : C.Over v b e) {Q : w340002[X]} (hQ : Q.eval b ≠ 0) :
    v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap w340002 Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, w573381.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact w271601 v.1 _ (w438087 v) (w932050 C w573381) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := w573381.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (i : K →+* w340002)
  {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω)

theorem v827334.w089446 (w887421 : w993289) (hPK : w228358) (hN : w259900)
    (hg : M.w597018 i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : v686540 A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin w340002 {C.t})
      (C.v407508 (v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (v080867 ((algebraMap w340002 Ω).comp i) C.t y A /
          v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ))) := by
  refine (w887421 Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, w573381⟩ := (w887421 Ω C).1 v hvt
  have he : e ≤ δ := ((w887421 Ω C).2.1 v b e w573381).trans (M.w726426 i C y hg).2
  have hy : v.1 y ≤ 1 := C.w398225 hvt (M.w929658 i C y hg)
  set j : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with hj
  have w647932 : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have w684780 : v.1 (v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ)) = exp (-((e * m : ℕ) : ℤ)) := by
    rw [w213768, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, w573381.2,
      w233384 C w573381 (eval_divByMonic_pow_rootMultiplicity_ne_zero b w647932), mul_one,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [w213768 i C.t y M.R, ← hj]
    have w221876 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hPK Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ w573381 he w221876 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id w340002) w221876
    · rw [map_div₀, w684780, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (w950047 v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hN K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, w684780, hm0]
    simpa using w950047 v i hvt hy A'

end w403962.w578840
