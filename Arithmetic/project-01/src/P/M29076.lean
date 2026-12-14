import P.M36312
import P.M55328

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial Finset w080456

variable {r k : ℕ}

private def w719858 (I : Finset (Fin (r * k))) : Prop := w532678 (k := k) (v530034 I) = I

private instance : DecidablePred (w719858 (r := r) (k := k)) := fun _ => decEq _ _

private theorem w559095 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ w891010 r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (w104577.1 h).2).le.trans hm

private theorem w215700 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (w532678 (k := k) μ).card = μ.degree := by
  rw [← w611063, w511828 hμ]

private theorem w673529 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    w719858 (w532678 (k := k) μ) := by
  unfold w719858
  rw [w511828 hμ]

private def w622808 {m : ℕ} (hm : m ≤ k) :
    {I : w489830 m (r * k) // w719858 I.1} ≃ {μ // μ ∈ w891010 r m} where
  toFun I := ⟨v530034 I.1.1, w474894 I.1⟩
  invFun μ := ⟨⟨w532678 μ.1, by
    rw [w215700 (w559095 hm μ.2)]
    exact w104577.1 μ.2⟩, w673529 (w559095 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (w511828 (w559095 hm μ.2))

private def w142755 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (w489830 m (r * k)) (w489830 m (r * k)) R := fun I I' =>
  if w719858 I.1 then w983724 Φ (v530034 I.1) (v530034 I'.1) else if I' = I then 1 else 0

private theorem w469073 {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : w521411 m Φ G) :
    IsUnit (w142755 (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => w719858 I.1) (fun I hI I' hI' => by
    simp only [w142755, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (w142755 (k := k) m Φ) (fun I => ¬w719858 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold w142755
    rw [ite_eq_right I.2]
    by_cases w743437 : I = I'
    · subst w743437
      simp
    · rw [ite_eq_right w743437, ite_eq_right (fun h => w743437 (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ w891010 r m} {μ // μ ∈ w891010 r m} R := fun μ ν =>
    w983724 Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ w891010 r m} {μ // μ ∈ w891010 r m} R := fun μ ν =>
    w983724 G μ.1 ν.1
  have w623877 : Matrix.toSquareBlockProp (w142755 (k := k) m Φ) (fun I => w719858 I.1) =
      A.submatrix (w622808 hm) (w622808 hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold w142755
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact w336167 hG ν.1 0 (by
        rw [map_zero]
        exact (w104577.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (w104577.1 μ.2).2
    rw [w933660 hΦ hT (w104577.1 μ.2).2, coeff_monomial, ← sum_coe_sort (w891010 r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ w891010 r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * w983724 Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, w623877, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def w419460 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : w489830 m (r * k)) : ℕ :=
  if w719858 I.1 then m * Fintype.card (w489830 m (r * k)) + ρ (v530034 I.1)
  else
    (Fintype.equivFin (w489830 m (r * k)) I : ℕ) + Fintype.card (w489830 m (r * k)) * I.1.card

private theorem w311980 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : w489830 m (r * k)}
    (hI : ¬w719858 I.1) : w419460 ρ I < m * Fintype.card (w489830 m (r * k)) := by
  simp only [w419460, ite_eq_right hI]
  have h1 := (Fintype.equivFin (w489830 m (r * k)) I).2
  have h2 : Fintype.card (w489830 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (w489830 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem w233479 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : w489830 m (r * k)}
    (hI : w719858 I.1) : m * Fintype.card (w489830 m (r * k)) ≤ w419460 ρ I := by
  simp only [w419460, ite_eq_left hI]
  omega

private theorem w210242 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : w489830 m (r * k)} (hI : ¬w719858 I.1) (hI' : ¬w719858 I'.1)
    (h : I.1.card < I'.1.card) :
    w419460 ρ I < w419460 ρ I' := by
  simp only [w419460, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (w489830 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (w489830 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem w719697 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : w489830 m (r * k)} (hI : ¬w719858 I.1) (hI' : ¬w719858 I'.1)
    (h : w419460 ρ I < w419460 ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (w210242 ρ hI' hI hc).le)

private theorem w020260 {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (w891010 r m)) :
    Function.Injective (w419460 (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : w719858 I.1 <;> by_cases hI' : w719858 I'.1
  · simp only [w419460, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (w474894 I) (w474894 I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg w532678 this).trans hI'))
  · have := w311980 ρ hI'
    have := w233479 ρ hI
    omega
  · have := w311980 ρ hI
    have := w233479 ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (w210242 ρ hI hI' hc).ne
    · simp only [w419460, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (w210242 ρ hI' hI hc).ne'

private theorem w282959 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (v530034 J) (if J = a then x else 0) = if J = a then monomial (v530034 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def w975748 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem w672149 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : v530034 I₀ = v530034 I) :
    w128203 (w975748 N I I₀) = 0 := by
  simp only [w128203, w975748, map_sub, sum_sub_distrib, w282959, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem w678962 {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    w231151 s (w975748 N I I₀) I' =
      N * w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [w231151, w975748, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem w822744 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    w733528 x I I = 1 := by
  simp [w733528]

private theorem w979461 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : w733528 x I J = 0 := by
  simp [w733528, h]

private def w802515 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = w532678 α then P.coeff α else 0

private theorem w130693 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    w128203 (w802515 (k := k) P) = P := by
  simp only [w128203, w802515, map_sum, w282959]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [w511828 (hP α hα)]

private theorem w460918 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    w548576 ℓ (w802515 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = w532678 α
  · obtain ⟨α, hα, rfl⟩ := h
    have w107972 : w802515 (k := k) P (w532678 α) = P.coeff α := by
      rw [w802515, sum_eq_single α]
      · simp
      · intro β hβ w713276
        rw [ite_eq_right]
        intro heq
        apply w713276
        rw [← w511828 (k := k) (hP β hβ), ← heq, w511828 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [w107972, w215700 (hP α hα)]
    exact hle α
  · have w107972 : w802515 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [w107972, Int.cast_zero, abs_zero, zero_mul]
    exact hB

section w738162
variable {F : Type} [Field F]

private theorem w200475 {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : w489830 m (r * k)} (hI : w719858 I.1) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m Φ) I c =
      (aeval Φ (w576920 s (w128203 c))).coeff (v530034 I.1) := by
  rw [w099176 s hΦ c hc (by rw [w611063]; exact I.2.2)]
  unfold w246914 w142755
  simp only [hI, ite_true]
  rfl

private theorem w859753 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : w489830 m (r * k)} (hI : ¬w719858 I.1) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m Φ) I c =
      w231151 s c I.1 := by
  unfold w246914 w142755
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end w738162

theorem w721609 : w701582 := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨w682469⟩
  obtain ⟨G, hG⟩ := w682469.inv
  have hΦ : ∀ i, constantCoeff (w682469.Φ i) = 0 := fun i => (hG.1 i).1
  have w152520 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : w489830 m (r * k), ∀ i, v530034 I.1 i ≤ k :=
    fun I => w559095 hm (w474894 I)
  have hwt : ∀ I : w489830 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := w142755 m w682469.Φ
    unit := w469073 hm hG
    adapted := ?_
    rank := w419460 w682469.rank
    rank_inj := w020260 w682469.rank_inj
    step := fun I => if w719858 I.1 then w682469.step (v530034 I.1) else 1
    w589762 := ?_
    wt := fun I => if w719858 I.1 then w682469.wt (v530034 I.1) else ℓ * I.1.card
    w569586 := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold w142755 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (w908213 hΦ (by rw [w611063, w611063]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact w682469.w589762 _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp w152520
  · intro I
    split_ifs
    · exact w682469.w569586 _ (w474894 I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : w719858 I.1
    · obtain ⟨P, hP, w734129, w579418, hle⟩ := w682469.shift (v530034 I.1) (w474894 I) N
      have w248363 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := w130693 w248363
      have w107972 : v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w802515 P) = 0 := by
        rw [w335946, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨w802515 P, w107972, ?_, ?_, ?_⟩
      · rw [w200475 s hΦ _ w107972 hI, hdiag, w734129]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : w719858 I'.1
        · rw [w200475 s hΦ _ w107972 hI', hdiag]
          refine w579418 _ (w474894 I') ?_
          simp only [w419460, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((w311980 _ hI').le.trans (w233479 _ hI)))
      · refine w460918 w248363 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have w139591 : v530034 (w532678 (k := k) (v530034 I.1)) = v530034 I.1 :=
        w511828 (hbound I)
      have w713276 : I.1 ≠ w532678 (v530034 I.1) := fun h => hI h.symm
      have hcard : (w532678 (k := k) (v530034 I.1)).card = I.1.card := by
        rw [← w611063, w139591, w611063]
      have w984689 : w719858 (w532678 (k := k) (v530034 I.1)) := by
        unfold w719858
        rw [w139591]
      have w107972 : v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (w975748 N I.1 (w532678 (v530034 I.1))) = 0 := by
        rw [w335946, w672149 N w139591, map_zero]
      refine ⟨w975748 N I.1 (w532678 (v530034 I.1)), w107972, ?_, ?_, ?_⟩
      · rw [w859753 s w682469.Φ _ hI, w678962, w822744,
          w979461 _ (fun hs => w713276 (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : w719858 I'.1
        · rw [w200475 s hΦ _ w107972 hI', w672149 N w139591]
          simp [w576920]
        · have hc := w719697 w682469.rank hI hI' hlt
          rw [w859753 s w682469.Φ _ hI', w678962, w979461,
            w979461, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ w984689)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [w975748, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right w713276, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = w532678 (v530034 I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : w489830 m (r * k) => w719858 I.1)]
    have hoff : ∑ I : {I : w489830 m (r * k) // ¬w719858 I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if w719858 I.1.1 then w682469.wt (v530034 I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (w622808 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ w682469.total
    rw [← sum_coe_sort (w891010 r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := w559095 hm μ.2
    simp [w622808, w673529 hμ, w511828 hμ, w215700 hμ]

theorem w244967 : w701582 := w721609

end w439130.w906888
