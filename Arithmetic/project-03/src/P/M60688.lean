module
public import P.M35595
public import P.M30751
public import P.M99787
public import P.M88644
public import P.M35996
public import P.M49430

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V.w618655 w351061 UniqueFactorizationMonoid
open w387988.w897473.w563088

section Discriminant

private lemma w898134 {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma v948226 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : w887255 P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have w544475 : (P.map φ).Monic := hm.map φ
  have w308868 : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have w432456 : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, w544475, w432456⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have w795580 : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have w931161 : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) w544475
      (minpoly.dvd L y w432456) (by rw [w308868, w795580])
  have hsep : (P.map φ).Separable :=
    w931161 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have w354899 : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, w308868, derivative_map, resultant_map_map, w354899, map_zero]

private lemma w250281 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma w528462 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (w795580 : w027929 P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have w513159 : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact w795580.2 _
  have w675267 : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact w513159 _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact w795580.2 _
                 · simp
  rw [w898134 hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (w250281 _ w675267).trans ?_
  rw [Fintype.card_fin]
  have hn := w795580.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section w597018

private def w950254 (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def w941396 (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (w950254 n g i) * X ^ i

private lemma w913513 (n g i : ℕ) : (w941396 n g).coeff i = w950254 n g i := by
  simp only [w941396, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold w950254
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def w717851 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma w128630 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : w717851 n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [w717851, MvPolynomial.optionEquivLeft_X_some]

private lemma w120099 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    w717851 n g z (MvPolynomial.X none) = X := by
  simp [w717851, MvPolynomial.optionEquivLeft_X_none]

private lemma w919798 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (w941396 P.natDegree g).map (w717851 P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, w913513]
  unfold w950254
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, w128630, w120099]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end w597018

section w617396
variable {σ : Type}

private lemma w415897 {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, v992012 b (f.coeff i)) (hh : ∀ i, v992012 b (h.coeff i)) :
    ∀ i j, v992012 b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, w231464 _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, w231464 _]

end w617396

section w125165

private lemma w378309 (n g i : ℕ) : v992012 (2 * g + 2) (w950254 n g i) := by
  unfold w950254
  split_ifs with h1 h2
  · have := w418337 Finset.univ _ fun (j : Fin (g + 1)) _ =>
      w586498 (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (w248387 (w721313 (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (w266155 (w721313 none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact w586498 (by omega) this
  · have := w191211 (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact w586498 (by omega) this
  · exact w231464 _

private lemma w873032 (n g i : ℕ) (hn : n ≤ g) :
    v992012 (3 * g + 2) ((derivative (w941396 n g)).coeff i) := by
  rw [coeff_derivative, w913513]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact w586498 (by omega) (w248387 (w378309 n g (i + 1)) (w191211 _ habs))
  · have : w950254 n g (i + 1) = 0 := by
      unfold w950254
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact w231464 _

variable {F : Type} [Field F] [NumberField F]

private lemma w488754 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _

private lemma w189626 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ v319926 P := by
  unfold v319926
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => w552000 _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _) hi
    · rw [notMem_support_iff.mp hj, w158926]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _
  · rw [notMem_support_iff.mp hi, coeff_zero, w158926]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _

private lemma w965820 {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (w795580 : w027929 P g) (hH : v319926 P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (w941396 n g).map (w717851 n g z) = P := w919798 hm w795580.2
  set Dg := resultant (w941396 n g) (derivative (w941396 n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = w717851 n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have w700477 : v992012 (2 * g * (5 * g + 2)) Dg := by
    have := w975226 _ (w415897 (b := 3 * g + 2) (w941396 n g)
      (derivative (w941396 n g)) n (n - 1)
      (fun i => w586498 (g := 2 * g + 2) (by omega)
        (by rw [w913513]; exact w378309 n g i))
      (fun i => w873032 n g i w795580.1))
    rw [Fintype.card_fin] at this
    refine w586498 ?_ this
    have := w795580.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (w717851 n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [w717851]
  have w152520 : 0 ≤ H := (w488754 P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (w189626 P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast w795580.1
  have w997474 : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, w120988]
  rw [w898134 hm hpos, hres, w997474, hcoeff]
  refine (w592948 (w152574 Dg w700477 j) z).trans ?_
  gcongr

end w125165

section Constants

private lemma w526749 {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    w218170.w015623 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have w778835 : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have w641148 : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ w778835
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans w641148
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.w016201 i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      w218170.w015623 n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold w218170.w015623
    exact hG.v904578 (hG.v435866 h1) (hG.w089393 h2)
  have hc1 : w218170.w015623 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.v904578 hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.v904578 hN1 hN1)
  have w221389 : w218170.w015623 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.v904578 (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have w911673 := hG.v707039 h5 (one 5)
  have h7 := hG.v904578 (lv w221389 (by norm_num)) w911673
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem w055206 : w857685 := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm w795580 hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le w795580.1
  have w152520 : 0 ≤ H := (w488754 P).trans hH
  have hΔ := v948226 hP hm
  have hD := w528462 hm hpos w795580
  obtain ⟨hK1, hK2⟩ := w526749 hL hg
  have hc0 : (0 : ℝ) ≤ w218170.w015623 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (w965820 hm hpos w795580 hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 w152520, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, w497873 _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (w758060 P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((w218170.w015623 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (w218170.w015623 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have w221389 : (0 : ℝ) ≤ w218170.w015623 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg w221389 w152520]

end w387988.w897473
