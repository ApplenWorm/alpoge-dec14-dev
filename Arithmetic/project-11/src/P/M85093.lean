import P.M30137

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
namespace w000119
open Polynomial

theorem w224677 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem w068419 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem v472125 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : w206100 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          w224677 _ F
  have w518909 : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact w068419 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((w206100 F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, w089804 hF, w174107 hF, MvPolynomial.map_C]
    rfl
  have w795580 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, w566172 hF hk, map_zero]
  have w727681 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have w049608 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm w795580 (le_natDegree_of_ne_zero w727681)
  have w074390 : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [w338210, w049608]
  intro h0
  apply w741894 (fun h => w727681 (by rw [h, coeff_zero]))
    (w211741 _ w518909)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← w074390, ← w049608] at this
  exact this

theorem w829185 (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (w357961.w080701.w702044 p) c ≠ 0 := by
  have : CharP (w357961.w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w357961.w080701.w702044 p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (w357961.w080701.w702044 p) p]
  exact hc

theorem w599089 {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (w795580 : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (w206100 F 1 0))
    (ha : ψ (w206100 F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have w089491 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [w224677, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have w308868 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (w206100 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have w382668 : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, w795580 k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at w089491 hres w308868 w382668
  have w370584 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right w382668 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) w382668 w370584
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have w960908 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← w089491]
    exact hx'
  obtain ⟨h, hh⟩ := w960908
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have w911673 : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (w206100 F 1 0)) := by
    rw [← w308868]
    have w860464 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp w860464 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit w911673 ((Ne.isUnit ha).map MvPolynomial.C)
  have w376869 : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have w004267 := w376869.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using w004267

theorem w685292 {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem w885956 {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := w998783 (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (w671108 m n hP (w024851 hP))
  rw [← w685292] at hW
  exact w495099 _ _ hW

theorem w180868 (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ w859874 F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold w859874
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w810856 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem w844373 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using w810856 f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem w155355 {d N : ℕ} {A w189078 L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (w748681 : A ≤ L)
    (w821773 : 1 ≤ w189078) (hC : w189078 ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * w189078) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have w831488 : 1 ≤ L := hA1.trans w748681
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w271105 : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have w341834 : 0 ≤ Real.log L := Real.log_nonneg w831488
  have w714531 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w835975 : 0 ≤ Real.log d := Real.log_nonneg w110546
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have w128625 : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos w128625).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 w128625.le)
  have w986481 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have w262360 : (0 : ℝ) < L := by linarith
  have w579870 : (0 : ℝ) < d := by linarith
  have w190810 : Real.log w189078 ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul w986481.ne' (by positivity), Real.log_pow, Real.log_mul w579870.ne' w262360.ne'] at this
    exact this
  have w138681 : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) w748681
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < w189078).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul w271105 (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right w271105 (by positivity)
  have w469865 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have w999239 : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have w780940 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right w780940 w341834]

theorem w058253 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : w206100 F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (w000881 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    w439130.v023688 (w206100 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (w859874 F)) := by
  have w106157 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact w538390 hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← w000881, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have w262360 : 0 ≤ w859874 F := by unfold w859874; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ w859874 F := by
    intro k
    obtain ⟨m, hm, -⟩ := w495099 (P.coeff k) _ (w106157 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact w180868 F _
  have w029106 : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, w566172 hhom hk, map_zero]
  have w924791 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * w859874 F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ w859874 F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) w262360
        _ = d * w859874 F := mul_comm _ _
    · rw [w029106 (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) w262360
  have hres := w844373 f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) w262360)
    (fun k => (hfB k).trans (le_mul_of_one_le_left w262360 w110546)) w924791
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((w206100 F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have w748681 : |((w206100 F 1 0 : ℤ) : ℝ)| ≤ w859874 F := by rw [w174107 hhom]; exact w180868 F _
  have w821773 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold w439130.v023688
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 w821773)]
  exact w155355 hd (by omega) hA1 w748681 w821773 hres

theorem w537036 (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ w206100 F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (w357961.w080701.w702044 p)) F) := by
  refine w599089 (K := w357961.w080701.w702044 p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact w566172 hhom hk)
    (by rw [← hP, w089804 hhom, w174107 hhom]) (w829185 p hpa) ?_
  intro h
  apply w829185 p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end w000119

open Polynomial w000119 in
theorem w614909 : w370235 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have w106157 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact w538390 hhom k
  have hr0 := w000119.v472125 hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, w000881, huniq⟩ := w885956 w106157 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨w206100 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    w058253 hP hd hhom ha m0 w000881 hc, ?_⟩
  intro p _ w105227
  have hpa : ¬ (p : ℤ) ∣ w206100 F 1 0 := fun h => w105227 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => w105227 (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, w537036 p hP hd hhom m0 hpa hpc⟩

end w403962.w926509

end
