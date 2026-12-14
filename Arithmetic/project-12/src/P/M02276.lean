import P.M84640

noncomputable section
namespace w439130.v817492
open NumberField IsDedekindDomain Height Module WithZero IntermediateField w439130.w559789 w439130.w559789.Field w208215
open w439130.w559789.Field.w881496

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem v473267 (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem w495199 (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := v473267 (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem w353605 (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := w495199 n

theorem w072318 {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := v473267 (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem w019388 (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem w918537 (x y : M) (j : Fin 4) :
    logHeight₁ (w582710 x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := w353605 (M := M) 2
  have a1 := v473267 x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have w560602 := logHeight₁_mul_le 2 (y ^ 2)
  have w531508 := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 w560602 w531508
  fin_cases j <;> simp [w582710, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem w438168 (hx : x ≠ 0) (hy : y ≠ 0) (g : w915440 x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold w915440 at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := w353605 (M := M) 2
  have a1 := w072318 (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := w072318 (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := v473267 (2 * x / (x + 1) ^ 2) (-2)
  have w560602 := v473267 (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have w531508 := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have w142267 := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := v473267 x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 w560602 w142267 a7
  rw [logHeight₁_inv] at w531508
  rw [← div_eq_mul_inv] at w142267
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem w020287 (hx : x ≠ 0) (hy : y ≠ 0) (g : w915440 x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := w353605 (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := w438168 hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := w072318 (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [w072318 (x := w) (a := 4) (b := 8) (by linear_combination h), w353605 (M := M) 4, w353605 (M := M) 8]
    · have := w072318 (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (w438168 hy hx (w745372 x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem w046142 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : w915440 x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (w376869 : w888211 S (w582710 x y)) : (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + v655071 (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := v473267 ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [v473267 (4 * x) 3, logHeight₁_mul_le 4 x, w353605 (M := F) 3, w353605 (M := F) 4, w353605 (M := F) 7,
      w353605 (M := F) 8]
  have f2 := w471023 (2 : F) two_ne_zero
  have c1 := w204121 (· ∈ S) _ hS f2
  have c2 := (w518561 (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := w509790 v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (w353605 2)
  have w004698 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      v655071 A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace w004698 : {v | A v}.Finite := w004698.subset fun v w573381 => (hA v).1 w573381
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v w573381 => by
    rw [hA, not_or, not_not] at w573381; exact w573381
  obtain ⟨Z, w512847⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨w985113, w137131⟩ : ∃ w985113 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, w985113 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have w051239 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w512847 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm, w340610⟩ := (w372073 v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at w340610
      exact w376869 v w651042 w340610
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (hPl v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm⟩ := (w372073 v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have w075897 : ∀ v, w985113 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w137131 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hgm⟩ := (w372073 v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have w230147 := w518561 x 4 Z hx w051239
  have w860387 := w518561 x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have w344235 := w518561 _ 2 w985113 hg w075897
  rw [logHeight₁_inv] at w860387
  have hxf := w471023 x hx
  have w179284 : {v | Z v}.Finite := hxf.subset fun v w573381 => ne_of_lt ((w512847 v).1 w573381).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v w573381 => ne_of_gt ((hPl v).1 w573381).2
  have hGf : {v | w985113 v}.Finite :=
    (w471023 _ hg).subset fun v w573381 => ne_of_lt ((w137131 v).1 w573381).2
  have w798805 : {v | Pl v ∨ w985113 v}.Finite := (hPf.union hGf).subset fun v w573381 => w573381
  have w832939 : {v | Z v ∨ (Pl v ∨ w985113 v)}.Finite := (w179284.union w798805).subset fun v w573381 => w573381
  have w830737 : {v | A v ∨ (Z v ∨ (Pl v ∨ w985113 v))}.Finite := (w004698.union w832939).subset fun v w573381 => w573381
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ w985113 v)) := by
    intro v w573381
    by_cases w057364 : A v
    · exact Or.inl w057364
    right
    rcases w573381 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨w057364, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((w512847 v).2 ⟨w057364, hx1⟩)
      · refine Or.inr (Or.inr ((w137131 v).2 ⟨w057364, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := w011796 _ _ w830737 hcov
  have h2 := w204121 A _ w004698 w832939
  have h3 := w204121 Z _ w179284 w798805
  have h4 := w204121 Pl w985113 hPf hGf
  push_cast at w230147 w860387 w344235
  linarith

theorem w443447 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : w295008 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : w619517 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (w376869 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * v655071 (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w763331 : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ v655071 (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le w763331
  push_cast
  obtain ⟨σ, X, Y, l, hX, w597482, hl, hG, hs⟩ := w589633 _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := w020287 (x := X) (y := Y) (by simpa using hX) (by simpa using w597482) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((w582710 X Y j : M) : AlgebraicClosure F) = w582710 (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := w422680 F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (w582710 X Y 0)⁻¹ * w582710 X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((w582710 X Y 0 : M) : AlgebraicClosure F)⁻¹ * (w582710 X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (w582710 X Y 0)⁻¹ (w582710 X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [w918537 X Y 0, w918537 X Y j]
    have t := w019388 ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * w582710 X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := w941812 _ X Y l hX w597482 hl hG hF ((w855911 _ X Y l hX w597482 hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := w438109 _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map w597482) hl
    hG hs i
  have t := w019388 (w582710 x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • w582710 x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (v655071 (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := w072318 (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [w353605 (M := F) 2, w353605 (M := F) 3]
    have h1 := w046142 hS hx hy g q (w216033 S s π c x y i hπ hc e' w376869)
    have h2 := mul_le_mul_of_nonneg_right (hA _ w012630 3 _ 8 w475141 F rfl x
      (by rw [w218187]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int w379523,
      w335489, w218187, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [w918537 x y 0, w918537 x y 1, w918537 x y 2, w918537 x y 3, (w438168 hx hy g).1]

open w439130.V.w618655 w387988 w832602.v556251 w559789.w451509 in
theorem w920736 {s : Fin 4 → F} (p : v774258 s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * v655071 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : w611714 s ≤ v655071 (· ∈ S) := w011796 _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have w376869 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v w573381 e => by
      obtain ⟨k, -, w568829⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v w573381 k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq w568829).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← w568829]
  refine (w230105 F s p).elim (fun y => (w443447 hS (w786419 (w110834 w701237)) i p.2.1 y w376869).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((w710386 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * w949699 w365714 w602439 E.w160042 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (w949699 w365714 w602439 E.w160042 e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := w205574 (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (w365714 e e n) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by w842031)
      have b : Le 5 5 x (w602439 e e n) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by w842031)
      have c : Le 5 10 x (E.w160042 d (w365714 e e n)) :=
        .v350253 ((E.w397164 _ _).trans (w956406 9 _)) (by omega) (by w842031)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize w949699 w365714 w602439 E.w160042 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by w842031
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (w080053 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem w785177 (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (w376869 : ∃ i, n i ≠ 8)
    (p : v774258 fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * v655071 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := w376869
  refine w920736 hS p i fun v w573381 k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v w573381
  have g := fun j => w058713.w413764 _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem w973136 (N : ℕ) (h7 : 7 ≤ N) (w376869 : N ≠ 8) (c x : Fin 4 → F) (p : v774258 fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (v655071 fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (w920736 (w900915 c0) p 0 fun v w573381 k hk => ?_))
  have g := fun j => v455516 h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) w573381
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 w376869, fun j => (g j).1⟩

end w439130.v817492
