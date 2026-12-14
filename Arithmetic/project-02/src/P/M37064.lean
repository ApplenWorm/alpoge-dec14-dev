import P.M39943
import P.M66195

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem w563074 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem w309398 : w154556 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [w154556]

private theorem w233906 (P : (𝓞 K)[X][X]) : w154556 (-P) = w154556 P := by
  simp [w154556, house]

private theorem w744816 : w154556 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using w351759 (1 : (𝓞 K)[X][X]) 0

private theorem w879943 (k : ℕ) : w154556 ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : w154556 (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [w154556, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [w563074]
  refine (w351759 X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem w188613 (P : (𝓞 K)[X][X]) (i : ℕ) : w154556 (C (P.coeff i)) ≤ w154556 P := by
  rw [w030258]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using w179942 P

private theorem w534532 (P Q : (𝓞 K)[X][X]) : w154556 (P - Q) ≤ w154556 P + w154556 Q := by
  rw [sub_eq_add_neg, ← w233906 Q]
  exact w230402 P (-Q)

private theorem w517848 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    w154556 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, w154556 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w744816
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w477822 _ _).trans (mul_le_mul_of_nonneg_left ih (w179942 _))

private theorem w326759 {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    w154556 (P %ₘ g) ≤ w154556 P * (1 + w154556 g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + w154556 g := le_add_of_nonneg_right (w179942 g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (w179942 P) (one_le_pow₀ h1)
    have w220496 : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have w245098 : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have w082438 : w154556 Q ≤ w154556 P * (1 + w154556 g) := by
      have w438916 : w154556 T ≤ w154556 P * w154556 g := by
        refine (w477822 _ _).trans (mul_le_mul_of_nonneg_right ?_ (w179942 g))
        refine (w477822 _ _).trans ?_
        calc w154556 (C P.leadingCoeff) * w154556 (X ^ (P.natDegree - g.natDegree))
            ≤ w154556 P * 1 := mul_le_mul (w188613 P _) (w879943 _)
              (w179942 _) (w179942 _)
          _ = w154556 P := mul_one _
      calc w154556 Q ≤ w154556 P + w154556 T := w534532 P T
        _ ≤ w154556 P + w154556 P * w154556 g := by linarith
        _ = w154556 P * (1 + w154556 g) := by ring
    by_cases w307765 : Q = 0
    · rw [w245098, w307765, zero_modByMonic, w309398]
      exact mul_nonneg (w179942 P) (pow_nonneg (zero_le_one.trans h1) _)
    have w262404 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have w404670 : T ≠ 0 := mul_ne_zero (by simpa using w262404) hg.ne_zero
    have w966369 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using w262404) hg.ne_zero, natDegree_C_mul_X_pow _ _ w262404]
      omega
    have w334968 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have w997735 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree w307765 (degree_sub_lt_left ?_ hP0 w334968.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree w404670, w966369]
    rw [w245098]
    calc w154556 (Q %ₘ g) ≤ w154556 Q * (1 + w154556 g) ^ Q.natDegree := ih _ w997735 Q rfl
      _ ≤ w154556 P * (1 + w154556 g) * (1 + w154556 g) ^ (n - 1) :=
        mul_le_mul w082438 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (w179942 P) (zero_le_one.trans h1))
      _ = w154556 P * (1 + w154556 g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem w638463 {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem w189733 {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem w988879 {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem w850189 {δ m : ℕ} {Λ L : ℝ} (M : v827334 K δ Λ) (A : (𝓞 K)[X][X])
    (hA : v686540 A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((w458789 M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := w154556 M.g with w736681
  set E := w154556 A * (1 + H) ^ (m + N) with hE
  have w152520 : 0 ≤ H := w179942 M.g
  have w385406 : 1 ≤ 1 + H := le_add_of_nonneg_right w152520
  have w076856 : 0 ≤ E := mul_nonneg (w179942 A) (pow_nonneg (zero_le_one.trans w385406) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with w347918
  have hentry : ∀ i l, w154556 (C (Mat i l)) ≤ E := by
    intro i l
    rw [w347918, w638463]
    refine (w188613 _ _).trans ((w326759 M.monic _).trans ?_)
    have w795580 : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ w385406 w795580) (pow_nonneg (zero_le_one.trans w385406) _)
      (w179942 A)
    calc w154556 (A * X ^ (l : ℕ)) ≤ w154556 A * 1 :=
          (w477822 _ _).trans (mul_le_mul_of_nonneg_left (w879943 _) (w179942 A))
      _ = w154556 A := mul_one _
  have hchar : ∀ i l, w154556 (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (w534532 _ _).trans (add_le_add ?_ (hentry i l))
    by_cases w425870 : i = l
    · simpa [w425870] using w879943 (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ w425870, w309398]
  have w557112 : w154556 (w458789 M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [w458789, ← w347918, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive w154556 w309398.le w230402 _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have w728137 : w154556 (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (w517848 _ _).trans ?_
              calc ∏ i, w154556 (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => w179942 _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using w728137
            · simpa [hs, Units.smul_def, w233906] using w728137
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have w359652 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have w014067 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := w427196 M.sized.1
    push_cast at hs
    have w570746 : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have w110546 : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (w359652 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 w110546 (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have w010422 : w154556 A ≤ Real.exp (2 * m + L) := by
    calc w154556 A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast w427196 hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact w359652 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have w614209 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact w189733 (by positivity) w014067
  have w551005 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine w189733 (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul w010422 (pow_le_pow_left₀ (zero_le_one.trans w385406) w614209 _)
            (pow_nonneg (zero_le_one.trans w385406) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have w618006 : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [w359652 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have w785228 : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul w618006 (pow_le_pow_left₀ (by positivity) w551005 N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (w988879 (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((w312155 _ j k).trans (w557112.trans w785228))

end w439130.w845435
