module
public import P.M16860

@[expose] public section

noncomputable section

namespace w387988.w206840

open MvPolynomial Module w351061 w439130.V.w618655

variable {F : Type} [Field F]

private theorem w765067 [CharZero F] {j : F} (hj : j ^ 2 = -1) {a b : ℚ}
    (h : (a : F) + j * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
    have w602861 : j = ((-a / b : ℚ) : F) := by
      push_cast
      field_simp
      linear_combination h
    have hsq : ((-a / b) ^ 2 : ℚ) = -1 := by
      rw [w602861] at hj
      exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simpa using h

private theorem w135848 [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    LinearIndependent ℚ ![1, j] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [Rat.smul_def, Rat.smul_def, mul_one, mul_comm] at h
  exact w765067 hj h

private theorem w687163 [NumberField F] (hF : finrank ℚ F = 2) {j : F}
    (hj : j ^ 2 = -1) (K : MvPolynomial (Fin 2) F) :
    ∃ A B : MvPolynomial (Fin 2) ℚ, K = map (Rat.castHom F) A + C j * map (Rat.castHom F) B := by
  have hli := w135848 hj
  have hc : Fintype.card (Fin 2) = finrank ℚ F := by rw [Fintype.card_fin, hF]
  obtain ⟨b, hb1⟩ : ∃ b : Basis (Fin 2) ℚ F, ⇑b = ![1, j] :=
    ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hc).ge, Basis.coe_mk _ _⟩
  have hb (a : F) : a = (b.repr a 0 : F) + j * b.repr a 1 := by
    conv_lhs => rw [← b.sum_repr a]
    simp [hb1, Fin.sum_univ_two, Rat.smul_def, mul_comm]
  let A (k : Fin 2) : MvPolynomial (Fin 2) ℚ := ∑ m ∈ K.support, monomial m (b.repr (K.coeff m) k)
  have hA (k : Fin 2) (m : Fin 2 →₀ ℕ) : (A k).coeff m = b.repr (K.coeff m) k := by
    simp only [A, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]
  refine ⟨A 0, A 1, ?_⟩
  ext m
  simpa [hA, coeff_map] using hb (K.coeff m)

private theorem w340770 [CharZero F] (A : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![(x : F), y] (map (Rat.castHom F) A) = eval ![x, y] A := by
  rw [eval_map, show ((eval ![x, y] A : ℚ) : F) = Rat.castHom F (eval ![x, y] A) from rfl,
    eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem w989676 [NumberField F] : ht (2 : F) = Real.log 2 := by
  rw [show (2 : F) = ((2 : ℤ) : F) by norm_num, w602686]
  norm_num

private theorem w229109 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  rw [← Int.cast_natCast, w602686]
  have hpos : (0 : ℝ) < max |((c : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  have hmax : max |((c : ℤ) : ℝ)| 1 ≤ c + 1 := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) c])
    simp
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem w205607 [NumberField F] {g : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : v992012 g H) : w602223 g (map (Int.castRingHom F) H) := by
  refine ⟨le_trans (Finset.sup_mono (support_map_subset _ H)) hH.1, fun m => ?_⟩
  rw [coeff_map, eq_intCast, w602686]
  have hm : (H.coeff m).natAbs ≤ 2 ^ g := by
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm).trans hH.2
    · simp [notMem_support_iff.1 hm]
  have h1 : max |((H.coeff m : ℤ) : ℝ)| 1 ≤ 2 ^ g := by
    refine max_le ?_ (one_le_pow₀ one_le_two)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hm
  calc Real.log (max |((H.coeff m : ℤ) : ℝ)| 1) ≤ Real.log (2 ^ g) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) h1
    _ = g * Real.log 2 := Real.log_pow 2 g
    _ ≤ g := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Real.log_two_lt_d9.le.trans (by norm_num))

private theorem w875927 [NumberField F] {g c : ℕ} (hc : c ≤ g) {u : F}
    (hu : ht u = 0) : w602223 (g + 2) (X 0 + C (c : F) + C u * X 1) := by
  refine ⟨?_, fun m => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]
      omega
    · rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
  · have hX (i : Fin 2) : ht ((X i : MvPolynomial (Fin 2) F).coeff m) ≤ 0 := by
      rw [coeff_X]
      split_ifs <;> simp
    have hC : ht ((C (c : F) : MvPolynomial (Fin 2) F).coeff m) ≤ c := by
      rw [coeff_C]
      split_ifs
      · exact w229109 c
      · simp
    have h2 := Real.log_two_lt_d9
    have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul]
    refine (w080101 _ _).trans ?_
    push_cast
    linarith [w080101 ((X 0 : MvPolynomial (Fin 2) F).coeff m) ((C (c : F)).coeff m),
      w748277 u ((X 1 : MvPolynomial (Fin 2) F).coeff m), hX 0, hX 1]

private theorem w893758 [CharZero F] {j : F} (hj : j ≠ 0) (c : F)
    {P : MvPolynomial (Fin 2) F} (hP : P ≠ 0) :
    bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P ≠ 0 := by
  have h1 : (C j * C (2 * j)⁻¹ : MvPolynomial (Fin 2) F) = C 2⁻¹ := by
    rw [← C_mul]
    congr 1
    field_simp
  have h2 : (2 * C 2⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
  have hX : (fun i => bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] i)) = X := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, bind₁_X_right,
        bind₁_C_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (X 0 - X 1) * h1 + X 0 * h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
        map_mul, map_neg, bind₁_X_right, bind₁_C_right, Matrix.cons_val_zero]
      linear_combination -(X 0 - X 1) * h1 + X 1 * h2
  have hinv : bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P) =
        P := by
    rw [bind₁_bind₁, hX, bind₁_X_left]
    rfl
  exact fun h => hP (hinv.symm.trans ((congrArg _ h).trans (map_zero _)))

private theorem w211533 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R}
    (h : w536890 e t) (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem w984739 : w862525 := by
  intro G G' hGG' w890316 w534584 w399738 g c F _ _ τ j hF hj hτ hc x y ⟨H, w152520, w954584, w387121⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hj
  have w937123 : ht j = 0 := by
    have h4 : j ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj
    have := w773028 j 4
    rw [h4, w658758] at this
    push_cast at this
    linarith [w552000 j]
  set P := map (Int.castRingHom F) H with w799076
  have hPb : w602223 (g + 2) P := (w205607 w954584).mono (by omega)
  have hP0 : P ≠ 0 := fun h => w152520 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  set Q : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C j * X 1, X 0 + C (c : F) + C (-j) * X 1] with w880091
  set Q' : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C (-j) * X 1, X 0 + C (c : F) + C j * X 1] with w233936
  have w938476 : ht (-j) = 0 := by rw [w120988, w937123]
  have hQ (i : Fin 2) : w602223 (g + 2) (Q i) := by
    fin_cases i
    exacts [w875927 hc w937123, w875927 hc w938476]
  have hQ' (i : Fin 2) : w602223 (g + 2) (Q' i) := by
    fin_cases i
    exacts [w875927 hc w938476, w875927 hc w937123]
  set K := bind₁ Q P with w423438
  have hK := w534584 (g + 2) F P Q hPb hQ
  have w972609 : map (τ : F →+* F) K = bind₁ Q' P := by
    have w165650 : (fun i => map (τ : F →+* F) (Q i)) = Q' := by
      funext i
      fin_cases i <;> simp [w880091, w233936, hτ]
    rw [w423438, map_bind₁, w799076, map_map, w165650, RingHom.ext_int ((τ : F →+* F).comp _) _]
  have hK' := w534584 (g + 2) F P Q' hPb hQ'
  rw [← w972609] at hK'
  obtain ⟨A, B, hAB⟩ := w687163 hF hj K
  have w418776 (m : Fin 2 →₀ ℕ) : K.coeff m = (A.coeff m : F) + j * B.coeff m := by
    rw [hAB]
    simp [coeff_map]
  set N := 2 * G (g + 2) + 2 with w902749
  have h2 := Real.log_two_lt_d9
  have hcoeff (m : Fin 2 →₀ ℕ) :
      ht ((A.coeff m : ℚ) : F) ≤ (N : ℕ) ∧ ht ((B.coeff m : ℚ) : F) ≤ (N : ℕ) := by
    have w770460 : τ (K.coeff m) = A.coeff m - j * B.coeff m := by
      rw [w418776]
      simp [map_ratCast, hτ]
      ring
    have e1 : ((A.coeff m : ℚ) : F) = (K.coeff m + τ (K.coeff m)) / 2 := by
      rw [w770460, w418776]
      ring
    have e2 : ((B.coeff m : ℚ) : F) = (K.coeff m - τ (K.coeff m)) / (2 * j) := by
      rw [w770460, w418776]
      field_simp
      ring
    have w456038 := hK.2 m
    have w475049 : ht (τ (K.coeff m)) ≤ G (g + 2) := by simpa [coeff_map] using hK'.2 m
    have w303567 := w748277 (2 : F) j
    rw [w902749, e1, e2]
    push_cast
    constructor
    · linarith [w879351 (K.coeff m + τ (K.coeff m)) 2, w080101 (K.coeff m) (τ (K.coeff m)),
        w989676 (F := F)]
    · linarith [w879351 (K.coeff m - τ (K.coeff m)) (2 * j),
        w727055 (K.coeff m) (τ (K.coeff m)), w989676 (F := F)]
  have hsupp (m : Fin 2 →₀ ℕ) (hm : K.coeff m = 0) : A.coeff m = 0 ∧ B.coeff m = 0 :=
    w765067 hj ((w418776 m).symm.trans hm)
  have w845572 : eval ![(x : F), y] K = 0 := by
    have w573381 : (fun i => eval ![(x : F), y] (Q i)) =
        ![(x : F) + c + j * y, (x : F) + c - j * y] := by
      funext i
      fin_cases i
      · simp [w880091]
      · simp [w880091]
        ring
    change eval₂Hom (RingHom.id F) _ (bind₁ Q P) = 0
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval ![(x : F), y] (Q i)) P = 0
    rw [w573381, w799076, eval_map, ← w387121, aeval_def, algebraMap_int_eq]
  rw [hAB, map_add, map_mul, eval_C, w340770, w340770] at w845572
  have hxy := w765067 hj w845572
  have hK0 : K ≠ 0 := w893758 hj0 _ hP0
  have w795580 (R : MvPolynomial (Fin 2) ℚ) (hR : ∀ m, K.coeff m = 0 → R.coeff m = 0) :
      R.totalDegree ≤ 3 ^ N := by
    refine le_trans (Finset.sup_mono fun m hm => ?_) (hK.1.trans ?_)
    · exact mem_support_iff.2 fun h => mem_support_iff.1 hm (hR m h)
    · exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans' (by omega)
  have w346542 (q : ℚ) (h : ht (q : F) ≤ (N : ℕ)) : w684569 (3 ^ N) q := (w890316 F q N).2 h
  have hex : w536890 (G (3 ^ N)) ![x, y] := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => hK0 (by rw [hAB, hA, hB]; simp)
      exact w399738 (3 ^ N) B hB (w795580 B fun m h => (hsupp m h).2)
        (fun m => w346542 _ (hcoeff m).2) ![x, y] hxy.2
    · exact w399738 (3 ^ N) A hA (w795580 A fun m h => (hsupp m h).1)
        (fun m => w346542 _ (hcoeff m).1) ![x, y] hxy.1
  have hG := hGG'.1
  have h1 : g + 2 ≤ G^[1] g := hG.w188650 g
  have w850987 : 1000 ≤ G^[2] g := hG.w397981 g
  have hb2 : G (g + 2) ≤ G^[2] g := hG.v073861 h1
  have w924906 : 2 * G (g + 2) ≤ G^[3] g := hG.v904578 (by omega) hb2
  have w604278 : N ≤ G^[4] g := hG.v707039 w924906 (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have w957859 : 3 ^ N ≤ G^[5] g := hG.v049081 (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num)) w604278
  exact w211533 hex (hGG'.le (hG.v073861 w957859) (by norm_num))

end w387988.w206840
