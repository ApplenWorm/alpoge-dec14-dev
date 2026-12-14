import P.M29244

noncomputable section
namespace w439130.D.w980936
open NumberField Polynomial Module

theorem w697161 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ c.support) : m 0 + m 1 = n := by
  have h := hc (MvPolynomial.mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem w797177 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) :
    c.support.card ≤ n + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 0) (s := c.support) (t := Finset.range (n + 1))
    (by
      intro m hm
      have := w697161 hc hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (by
      intro m₁ hm₁ m₂ hm₂ he
      have h₁ := w697161 hc hm₁
      have h₂ := w697161 hc hm₂
      simp only at he
      ext i
      fin_cases i
      · exact he
      · simp only [Fin.mk_one, Fin.isValue]
        omega)
  simpa using h

theorem w853815 {K : Type} [Field K] [NumberField K] {c : MvPolynomial (Fin 2) K} {n : ℕ}
    (hc : c.IsHomogeneous n) {B M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M) (w639332 : ∀ m, house (c.coeff m) ≤ B)
    (v : Fin 2 → K) (φ : K →+* ℂ) (w573381 : ∀ i, ‖φ (v i)‖ ≤ M) :
    ‖φ (MvPolynomial.eval v c)‖ ≤ (n + 1) * B * M ^ n := by
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have w220495 : ∀ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ B * M ^ n := by
    intro m hm
    have w795580 : ∑ i ∈ m.support, m i = n := by
      have h := hc (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      simpa only [Finsupp.sum] using h
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_mul ((w439130.F.w315140.w968726 _ φ).trans (w639332 m)) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    calc ∏ i ∈ m.support, ‖φ (v i ^ m i)‖ ≤ ∏ i ∈ m.support, M ^ m i := by
          gcongr with i
          rw [map_pow, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (w573381 i) _
      _ = M ^ n := by rw [Finset.prod_pow_eq_pow_sum, w795580]
  calc ∑ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ ∑ _m ∈ c.support, B * M ^ n :=
        Finset.sum_le_sum w220495
    _ = c.support.card * (B * M ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) * (B * M ^ n) := by
        gcongr
        exact_mod_cast w797177 hc
    _ = (n + 1) * B * M ^ n := by ring

theorem w766086 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (w118198 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  unfold w118198
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
  fin_cases i <;> simp

theorem w652689 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a) {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) : (w118198 G).totalDegree ≤ a * N := by
  unfold w118198
  rw [eval₂_eq_sum_range, hG.deg]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
  have w999028 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.hom i w999028).totalDegree_le
  have h2 : ((MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by
      rw [MvPolynomial.totalDegree_X]; omega)
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le w999028
    rw [Nat.add_sub_cancel_left]
    nlinarith
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 ⊢
  omega

theorem w605448 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {B : ℝ}
    (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) : house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  have hc : (((∑ i ∈ s, f i : 𝓞 F)) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [hc]
  refine (w439130.F.w059793 _ _).trans ?_
  calc ∑ i ∈ s, house ((f i : 𝓞 F) : F) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w258455 {F : Type} [Field F] [NumberField F] {P : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ m, house ((P.coeff m : 𝓞 F) : F) ≤ B) (i : ℕ) (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.rename ![(0 : Fin 5), 2] P * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F) ≤ B := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs with hle
  · rw [mul_one]
    have hinj : Function.Injective (![(0 : Fin 5), 2]) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
    by_cases hex : ∃ u : Fin 2 →₀ ℕ, u.mapDomain ![(0 : Fin 5), 2] = μ - Finsupp.single 1 i
    · obtain ⟨u, hu⟩ := hex
      rw [← hu, MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hP u
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd ⟨u, hu⟩ hex)]
      simp [NumberField.house, hB]
  · simp [NumberField.house, hB]

theorem w216068 {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : w977590 a N G) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ B)
    (μ : Fin 5 →₀ ℕ) : house (((w118198 G).coeff μ : 𝓞 F) : F) ≤ (N + 1) * B := by
  have hsum : w118198 G = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) * MvPolynomial.X 1 ^ i := by
    unfold w118198
    rw [eval₂_eq_sum_range, hG.deg]
    rfl
  rw [hsum, MvPolynomial.coeff_sum]
  have w220495 : ∀ i ∈ Finset.range (N + 1), house ((((MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) *
      MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F)) : F) ≤ B := by
    intro i _
    exact w258455 hB (hc i) i μ
  have := w605448 _ _ w220495
  rw [Finset.card_range] at this
  exact_mod_cast this
theorem w842730 {F : Type} [Field F] [NumberField F] (u v : F) : house (u - v) ≤ house u + house v := by
  calc house (u - v) ≤ house u + house (-v) := by rw [sub_eq_add_neg]; exact house_add_le _ _
    _ = house u + house v := by simp only [NumberField.house, map_neg, norm_neg]


section w991617
variable {F : Type} [Field F] [NumberField F]

theorem w174059 (v : 𝓞 F) : max 1 (house (v : F)) = Real.exp (w439130.v896959.w168457 v) := by
  unfold w439130.v896959.w168457
  rw [Real.exp_log (by positivity)]

theorem w763970 (v : 𝓞 F) : house (v : F) ≤ Real.exp (w439130.v896959.w168457 v) :=
  (w174059 v) ▸ le_max_right _ _

theorem w212577 (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : w439130.v896959.w168457 v ≤ b := by
  unfold w439130.v896959.w168457
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem w514059 {d : ℕ} {D Y : ℝ} (hD : 1 ≤ |D|) (hY : 1 + Real.log |D| ≤ Y) :
    (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
  have hl : 0 ≤ Real.log |D| := Real.log_nonneg hD
  have w722820 : 1 ≤ Y := by linarith
  have hs : Real.sqrt |D| ≤ |D| := by
    have h1 := Real.sq_sqrt (le_trans zero_le_one hD)
    have h2 := Real.sqrt_nonneg |D|
    nlinarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have w441559 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have w682118 : (2 : ℝ) ^ d ≤ Real.exp d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) he1 d
  have w623693 : |D| = Real.exp (Real.log |D|) := (Real.exp_log (by linarith)).symm
  have hM : Real.sqrt |D| * 2 ^ d + 2 ≤ Real.exp (d + 2 + Real.log |D|) := by
    have h1 : Real.sqrt |D| * 2 ^ d ≤ Real.exp (Real.log |D| + d) := by
      rw [Real.exp_add, ← w623693]
      exact mul_le_mul hs w682118 (by positivity) (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (Real.log |D| + d) := Real.one_le_exp (by positivity)
    calc Real.sqrt |D| * 2 ^ d + 2 ≤ 3 * Real.exp (Real.log |D| + d) := by linarith
      _ ≤ Real.exp 2 * Real.exp (Real.log |D| + d) := by gcongr
      _ = Real.exp (d + 2 + Real.log |D|) := by rw [← Real.exp_add]; ring_nf
  have w983616 : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  calc (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp d * Real.exp (d + 2 + Real.log |D|) ^ d := by
        gcongr
    _ = Real.exp (d + d * (d + 2 + Real.log |D|)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
        apply Real.exp_le_exp.2
        have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h1 := mul_le_mul_of_nonneg_left hY (sq_nonneg ((d : ℝ) + 2))
        have h2 := mul_nonneg hl (add_nonneg (mul_nonneg w579870 w579870) (by positivity : (0 : ℝ) ≤ 3 * d + 4))
        nlinarith

theorem w837068 (x z m : 𝓞 F) (hx : x ≠ 0) {h Y : ℝ} (hh : 0 ≤ h)
    (hY : 1 + Real.log |(discr F : ℝ)| ≤ Y) (hxh : house (x : F) ≤ Real.exp (h + Y))
    (w355847 : house (z : F) ≤ Real.exp (h + 2 * Y)) (w371883 : house (m : F) ≤ Real.exp (finrank ℚ F * Y))
    (hN : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)|)
    (hm : m ∈ Ideal.span {z, x}) :
    ∃ u₁ w188269 : 𝓞 F, u₁ * x + w188269 * z = m ∧
      house (w188269 : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * Y) ∧
      house (u₁ : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * Y) := by
  set d := finrank ℚ F with hd
  have w110546 : 1 ≤ d := Module.finrank_pos
  have w850461 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have w722820 : 1 ≤ Y := by linarith
  obtain ⟨v₂, v₁, w573381⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨q, hq⟩ := w471683 x v₂ hx
  have hu₂ : house ((v₂ - q * x : 𝓞 F) : F) ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) := by
    have hc := w514059 (d := d) hD hY
    calc house ((v₂ - q * x : 𝓞 F) : F) ≤ house (x : F) * (d * (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d) := hq
      _ ≤ Real.exp (h + Y) * Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by gcongr
      _ = Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) := by rw [← Real.exp_add]; ring_nf
  refine ⟨v₁ + q * z, v₂ - q * x, by rw [← w573381]; ring, hu₂, ?_⟩
  · set w188269 := v₂ - q * x
    set u₁ := v₁ + q * z
    have hrel : ((u₁ : 𝓞 F) : F) * x = (m : F) - (w188269 : F) * z := by
      have : u₁ * x = m - w188269 * z := by rw [← w573381]; ring
      exact_mod_cast congrArg (fun w : 𝓞 F => (w : F)) this
    set A : ℝ := 2 * h + (((d : ℝ) + 2) ^ 2 + 3) * Y
    have w728137 : house ((u₁ : F) * x) ≤ 2 * Real.exp A := by
      rw [hrel]
      have h1 : house ((m : F) - (w188269 : F) * z) ≤ house (m : F) + house (w188269 : F) * house (z : F) := by
        calc house ((m : F) - (w188269 : F) * z) ≤ house (m : F) + house (-((w188269 : F) * z)) := by
              rw [sub_eq_add_neg]; exact house_add_le _ _
          _ = house (m : F) + house ((w188269 : F) * z) := by simp only [NumberField.house, map_neg, norm_neg]
          _ ≤ house (m : F) + house (w188269 : F) * house (z : F) := by gcongr; exact house_mul_le _ _
      have h2 : house (m : F) ≤ Real.exp A := w371883.trans (Real.exp_le_exp.2 (by
        have : (d : ℝ) ≤ ((d : ℝ) + 2) ^ 2 + 3 := by nlinarith
        nlinarith))
      have h3 : house (w188269 : F) * house (z : F) ≤ Real.exp A := by
        calc house (w188269 : F) * house (z : F) ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) * Real.exp (h + 2 * Y) :=
              mul_le_mul hu₂ w355847 (house_nonneg _) (Real.exp_pos _).le
          _ = Real.exp A := by rw [← Real.exp_add]; congr 1; ring
      linarith
    have w978027 : max 1 (house (x : F)) ^ (d - 1) ≤ Real.exp (((d : ℝ) - 1) * (h + Y)) := by
      have : max 1 (house (x : F)) ≤ Real.exp (h + Y) := max_le (Real.one_le_exp (by linarith)) hxh
      calc max 1 (house (x : F)) ^ (d - 1) ≤ Real.exp (h + Y) ^ (d - 1) := by gcongr
        _ = Real.exp (((d : ℝ) - 1) * (h + Y)) := by
            rw [← Real.exp_nat_mul, Nat.cast_sub w110546, Nat.cast_one]
    refine w439130.F.w315140.v594145 _ (Real.exp_pos _).le fun φ => ?_
    have key := w102711 (u₁ : F) x φ
    have w128625 : 0 < Real.exp ((d : ℝ) * h - d) := Real.exp_pos _
    have hbound : ‖φ (u₁ : F)‖ * Real.exp ((d : ℝ) * h - d) ≤
        2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) :=
      calc ‖φ (u₁ : F)‖ * Real.exp ((d : ℝ) * h - d) ≤ ‖φ (u₁ : F)‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
            gcongr
        _ ≤ house ((u₁ : F) * x) * max 1 (house (x : F)) ^ (d - 1) := key
        _ ≤ 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) :=
            mul_le_mul w728137 w978027 (by positivity) (by positivity)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hfin : 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) ≤
        Real.exp (h + (((d : ℝ) + 2) ^ 2 + 2 * d + 4) * Y) * Real.exp ((d : ℝ) * h - d) := by
      calc 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) ≤
            Real.exp 1 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) := by gcongr
        _ = Real.exp (1 + A + ((d : ℝ) - 1) * (h + Y)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 2 * d + 4) * Y + ((d : ℝ) * h - d)) := by
            apply Real.exp_le_exp.2
            simp only [A]
            nlinarith
        _ = _ := by rw [Real.exp_add]
    have := hbound.trans hfin
    exact le_of_mul_le_mul_right this w128625

end w991617

theorem w173215 {F : Type} [Field F] [NumberField F] {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : w977590 a N w452882) : w042895 a N (w569867 w452882) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]; exact (hG.hom i hi).map _⟩

theorem w368657 {F : Type} [Field F] [NumberField F] (x z : 𝓞 F) :
    (algebraMap (𝓞 F) F).comp (MvPolynomial.eval ![x, z]) =
      (MvPolynomial.eval ![(x : F), (z : F)]).comp (MvPolynomial.map (algebraMap (𝓞 F) F)) :=
  MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp)

theorem w662913 {F : Type} [Field F] [NumberField F] {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : w977590 a N w452882) (hN : 1 ≤ N) {Λ : ℝ}
    (hc : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) {s t : F}
    (w167635 : (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t]) s = 0) (x z : 𝓞 F) (hzx : (z : F) = t * x)
    {M : ℝ} (hM : 1 ≤ M) (w755455 : house (x : F) ≤ M) (w926280 : house (z : F) ≤ M) :
    ∃ y : 𝓞 F, (y : F) = s * (x : F) ^ a ∧ w452882.eval₂ (MvPolynomial.eval ![x, z]) y = 0 ∧
      house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * M ^ a) := by
  have hF := w173215 hG
  have w736210 := w139687 hF (x : F) w167635
  have w573381 : (![(x : F), (x : F) * t] : Fin 2 → F) = ![(x : F), (z : F)] := by rw [hzx, mul_comm]
  rw [w573381] at w736210
  have hcomm := w368657 x z
  have hint : IsIntegral (𝓞 F) (s * (x : F) ^ a) := by
    refine ⟨w452882.map (MvPolynomial.eval ![x, z]), hG.monic.map _, ?_⟩
    rw [eval₂_map, hcomm, ← eval₂_map]
    exact w736210
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, hy, ?_, ?_⟩
  · apply IsFractionRing.injective (𝓞 F) F
    rw [map_zero, Polynomial.hom_eval₂, hcomm, ← eval₂_map, hy]
    exact w736210
  · have hΛ : ∀ i m, house ((w569867 w452882).coeff i |>.coeff m) ≤ Real.exp Λ := by
      intro i m
      rw [coeff_map, MvPolynomial.coeff_map]
      have h1 := hc i m
      rw [Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have w230514 : ∀ φ : F →+* ℂ, ∀ j, ‖φ ((![(x : F), (z : F)] : Fin 2 → F) j)‖ ≤ M := by
      intro φ j
      fin_cases j
      · exact (w439130.F.w315140.w968726 _ φ).trans w755455
      · exact (w439130.F.w315140.w968726 _ φ).trans w926280
    have he : 1 ≤ Real.exp Λ * ((a * N + 1 : ℝ)) := by
      have := Real.one_le_exp (le_trans (Real.log_nonneg (le_max_left 1 _)) (hc 0 0))
      nlinarith [(by positivity : (0 : ℝ) ≤ a * N)]
    have hy' : ((y : 𝓞 F) : F) = s * (x : F) ^ a := hy
    refine w439130.F.w315140.v594145 _ (by positivity) fun φ => ?_
    rw [hy', map_mul, map_pow]
    rw [eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ] at w736210
    have hlead : (w569867 w452882).coeff N = 1 := by
      have := hF.monic.coeff_natDegree
      rwa [hF.deg] at this
    rw [hlead, map_one, one_mul] at w736210
    have hφ := congrArg φ w736210
    rw [map_add, map_sum, map_zero, map_pow] at hφ
    simp only [map_mul, map_pow] at hφ
    refine w521418 hN (by positivity)
      (fun i => φ (MvPolynomial.eval ![(x : F), (z : F)] ((w569867 w452882).coeff i))) _ (fun i hi => ?_)
      (by rw [add_comm]; exact hφ)
    have hb := w853815 (hF.hom i hi.le) (Real.exp_pos Λ).le hM (hΛ i) _ φ (w230514 φ)
    refine hb.trans ?_
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    have h1 : ((a * (N - i) : ℕ) : ℝ) + 1 ≤ a * N + 1 := by
      have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast Nat.add_le_add_right this 1
    calc (((a * (N - i) : ℕ) : ℝ) + 1) * Real.exp Λ * M ^ (a * (N - i))
        ≤ ((a * N + 1) * Real.exp Λ) * M ^ (a * (N - i)) := by
          gcongr
      _ ≤ ((a * N + 1) * Real.exp Λ) ^ (N - i) * (M ^ a) ^ (N - i) := by
          rw [← pow_mul]
          gcongr
          rw [hk]
          exact le_self_pow₀ (by linarith) (by omega)
      _ = ((a * N + 1) * Real.exp Λ * M ^ a) ^ (N - i) := by rw [← mul_pow]

end w439130.D.w980936
