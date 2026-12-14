import P.M20682

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open w964983.P (w350410 w911733 v201174 E v879687)
open v568754 (v795964)
open W (w467740)
open w581521.w926680.T (v185148)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}
  {σ : w300491 g} {T : ℝ} {B₀ : w196953 D.L D.y₀}
abbrev w977481 {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := w810138.w994896.w871141

theorem w961876 (δ : w810138.w467740 g) (h : σ ∈ w499241 g) : w977481 δ.1 * w073643 σ = w073643 (w810138.v089970 δ.1 σ) * w810138.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (w977481 δ.1), w073643, w073643, fromBlocks_mul_fromRows, fromRows_mul, w810138.v089970,
    nonsing_inv_mul_cancel_right _ _ (((w465531 g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem w592602 (h : σ ∈ w499241 g) : w804872 (I • v708981 (w040329 σ)) = w073643 σ * ((w805591 (w199037 σ) * w073643 σ)⁻¹ * w805591 (w199037 σ)) := by
  obtain ⟨j, -, a, b⟩ := w648953 h
  have e : w804872 (I • v708981 (w040329 σ)) = (2 : ℂ)⁻¹ • (1 - I • v708981 (w040329 σ)) := by rw [w804872, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := w742645 (τ := σ) (Y := w804872 (I • v708981 (w040329 σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : w805591 (w199037 σ) * w804872 (I • v708981 (w040329 σ)) = w805591 (w199037 σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (w832667 (w199037 σ) σ ▸ w073868 h).isUnit]
section
variable (hB : w012146 D.L D.y₀ D.y₀ B₀)
include hB
theorem w677719 {M : w427199 D.n ℂ} (hx : x ∈ D.X) (a : N.v298013 D M) (t : N.w165337 D M x y) :
    ∃ u : Matrix (Fin (W.v426578 D)) (Fin (W.v426578 D)) ℂ, M * v795964 D B₀ x = v795964 D B₀ y * u ∧ u.det = D.w825404 M x := by
  have s := w174642.w942788.w561160 hB
  have p := w174642.w942788.w051792 (D := w174642.w942788.w871141 _) hB.2.1
  rw [← w964983.P.w307075, ← w964983.P.w577540] at s p
  have e := congrArg (· * of B₀) (w964983.P.w055653 w172982 w337615 hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * w825663 D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * w825663 D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [v795964, Matrix.mul_assoc]
  · rw [det_mul, ← w911733 hB, ← w964983.P.w917342, mul_left_comm, det_nonsing_inv_mul_det _ (w174642.w942788.v376252 hB).isUnit, mul_one]
theorem w332387 (hy : y ∈ D.X) : ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ y).det ≠ 0 ∧
    D.v132842 y = v795964 D B₀ y * (((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ y)⁻¹ * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := v054334 w350410 hy
  have f := ((w764984 _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨w174642.w942788.v376252 f, v568754.w852472 (v568754.w865828 w764984 hy) (w915505 hy) f.2.1 f.2.2⟩
theorem w520623 (x y : w295602 D.n ℝ) :
    D.w825404 (w595371 D y) x * ((of B₀)ᴴ * w825663 D.L ℂ * of B₀).det = ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ x).det := by
  rw [A.w564807, w964983.P.w917342, w911733 hB, v795964, v795964, conjTranspose_mul, Matrix.mul_assoc _ _ (w825663 D.L ℂ), ← w787345]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def w704041 (p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ w409063 D (w093127 l), 𝒥 x ≠ 0 ∧ ∀ y ∈ w409063 D (w093127 l),
  𝒥 x * star (𝒥 y) * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ x).det ^ p = C * (w805591 (w199037 (τ y)) * w073643 (τ x)).det ^ b
section
variable (h : w775528 D l r τ B q) (hB : w012146 D.L D.y₀ D.y₀ B₀) {𝒥 : w295602 D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem w839649 (k : w738794) {C : ℝ} (a : D.w750543 𝒥) (C0 : 0 < C) (e : ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, w704041 l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * w825663 D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', w174642.w942788.v376252 hB],
    fun x hx => ⟨w833129 h C0 e hx, fun y hy => ?_⟩⟩
  rw [← w520623 hB, w832667, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * w825663 D.L ℂ * of B₀).det ^ p * w455305 h k a C0 e hx hy
theorem w704041.ext {C : ℂ} (P : w704041 l τ B₀ p b 𝒥 C) (hx : x ∈ w409063 D (w093127 l)) (hy : y ∈ w409063 D (w093127 l)) (f : v714144 l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * (D.e2 ξ * v795964 D B₀ x)).det ^ p =
      C * (w805591 (w199037 (τ y)) * ((1 + w830936 r ξ) * w073643 (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * (D.e2 ξ * v795964 D B₀ x)).det ^ p)
    (G := fun ξ => C * (w805591 (w199037 (τ y)) * ((1 + w830936 r ξ) * w073643 (τ x))).det ^ b)
    (((w886874 fun i j => ?_).pow p).const_mul _) (((w886874 fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [w063846.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [w830936, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((w172982 D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := w677719 hB hx.1 ((w337615 D).1 _ (((w337615 D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, w247127, w187560⟩ := w754151 h hz hx
  obtain ⟨w586492, g1⟩ := w332387 hB hx.1
  have w780697 : ((v795964 D B₀ x)ᴴ * w825663 D.L ℂ * v795964 D B₀ z).det * u.det = ((v795964 D B₀ x)ᴴ * w825663 D.L ℂ * v795964 D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← w980206 w586492 g1, w964983.P.w925231 hx.1 c1, w964983.P.w529629 hx.1, add_sub_cancel, det_one, one_mul]
  replace w187560 := congrArg det w187560
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← w832667, ← w832667] at w187560
  rw [← w187560, mul_pow, ← mul_assoc, ← a1, ← w780697, mul_pow] at a2
  simp only [u1, w247127, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (w780697 ▸ w586492)))) ?_
  linear_combination star (𝒥 y) * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((v795964 D B₀ x)ᴴ * w825663 D.L ℂ * v795964 D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem w202140 (S : Subring ℂ) (A : Matrix ι ι ℤ) : w932335 S (w977481 A) := fun _ _ => intCast_mem S _
def w943200 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := w932335 v888293.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ w023567 T 1 ((d : ℂ) • (w977481 P' * H * w977481 P))
end
theorem w223069 (sp : w194740) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (w163463 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (w163463 u)ᵀ * Q = -(Q * w163463 u)) →
    w943200 (T ^ c) P P' (I • v708981 A) := by
  obtain ⟨c₀, sp⟩ := w405995 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : w163463 P * w163463 P' = 1 := by rw [← w798397, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, w163463 ((P' * u * P).submatrix ε ε) = (w163463 P' * w163463 u * w163463 P).submatrix ε ε := fun u => by
    rw [← w798397, ← w798397]; rfl
  have w571971 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((w163463 P)ᴴ * Q * w163463 P).submatrix ε ε) ((w163463 P' * A * w163463 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine w571971 ?_
      linear_combination (norm := noncomm_ring) w163463 P' * (hA + A * e' * A * w163463 P * w163463 P' * A + A * A * e' * A) * w163463 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (w163463 P) ∘ₗ
      LinearMap.mulLeft ℝ (w163463 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine w571971 ?_
        linear_combination (norm := noncomm_ring) (w163463 P)ᵀ * ((hU u m).2.2 + (w163463 u)ᵀ * e2 * Q + Q * e' * w163463 u) * w163463 P)
  have w475049 : ∀ i j, (w977481 P' * I • v708981 A * w977481 P) i j = I * (w163463 P' * A * w163463 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← w810138.w994896.w779682, ← w810138.w994896.w779682,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (w487574 t (by omega))), fun i j => ?_⟩
  · convert ((w202140 _ P).mul (show w932335 v888293.toSubring _ from fun i j => (w475049 i j).symm ▸ w322003 (d2 _ _).2)).mul (w202140 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (w977481 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, w475049, pow_one]
    exact W.w249835.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((v185148 _ _ t).trans (w487574 t (by omega))))
theorem w074208 (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ w825663 D.L ℝ *ᵥ w) ^ 2 ≤ w770535 D y v * w770535 D y w) {P : w473129 D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, w770535 D y (w283547 (P.1ᵀ i)) ≤ T ^ k) {w : w295602 D.n ℤ} (hw : w770535 D y (w283547 w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (w825663 D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => w084195 (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (w825663 D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (w825663 D.L ℤ * P.1)) ((P.1ᵀ * (w825663 D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (w825663 D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ w825663 D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [w697016 t ((w668994 (P.1ᵀ a) w ▸ cs _ _ :).trans (w023054 t (hP a) hw (w477217 hy _))),
        w697016 t ((w668994 (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (w023054 t (hP a) (hP b) (w477217 hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (w023054 t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem w457959.mono {P : w473129 D.n} {δ : w810138.w467740 g} (h : w457959 D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : w457959 D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.w513829 i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem w573453 (w293067 : w810138.w883958) (nu : w181703) (w398810 : w264673) (w652651 : w047011) (sp : w194740) : w572055 fun c q D _ l r τ B => ∃ m V R, w873665 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ w409063 D (w093127 l), w467740 D Z y → ∃ P δ, w457959 D τ y T P δ ∧
      w943200 T P.1 P⁻¹.1 (v926915 D.L (v337716 y)) ∧ w943200 T δ⁻¹.1 δ.1 (I • v708981 (w040329 (τ y))) := fun n g q => by
  obtain ⟨c, w420966⟩ := w420966 w293067 w398810 n g q
  obtain ⟨c', tr⟩ := tor nu w652651 n
  obtain ⟨c₁, sp⟩ := w223069 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 w456038 h => ?_⟩
  obtain ⟨m, V, R, z, w420966⟩ := w420966 D l r τ B n1 s1 w456038 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, w823203, w748634⟩, w420966⟩ := w420966 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have w079641 := (pow_mul _ _ _).ge.trans ((w487574 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have w097175 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, w943200 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      w943200 T' P P' H := fun ⟨a, d, w747348, w583709, w462446⟩ => ⟨a, d, w747348, w583709.trans w079641, fun i j => W.w249835.mono (w462446 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, w748634.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, w420966⟩ := w420966 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 w823203 w420966.hP
  obtain ⟨U', u1, w780697⟩ := w252059 h z hy u t t2 w748634
  obtain ⟨w630743, -, w367541, -⟩ := (w550940 g).1 _ (v458770 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, w420966.mono (by linarith) l1, ?_, w097175 (sp _ _ _ U' _ _ _ (by simp) t' (w810138.w645496.T.v135646 δ) w367541
    (by rw [pow_three, w630743, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (w780697 A a).2.2.2, ?_⟩)⟩
  · rw [v926915, w108612]
    refine w097175 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (w396750 (w915505 hy.1)) (w915505 hy.1).1
      (Submodule.mem_comap (f := w447472 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (w158903 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, w560602⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (w074208 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (w420966.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (w487574 t (by nlinarith))
      rw [w454314, show (ad D.L ℤ a).map _ = _ from (w158903 a).symm]
      exact (cs _ _).1.trans (w023054 t a3 ((w420966.hP j).trans_eq (pow_one T).symm) (w477217 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact w776408 (by rw [w798397, w798397, ← w158903, ← w158903, ← sub_eq_zero, ← w343292, w560602 a' m', w611040])
    · have := w343292 (L := D.L) y (w283547 a)
      rw [a2, w611040] at this
      rw [← w158903, w581521.L.w814766, w178655]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (w825663 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        w003932 (L := D.L) (w283547 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := w420966.hA _ (w780697 A a).1 i j
    rw [← w798397, ← w798397, w415748 (v458770 h hy) (w780697 A a).1 (w780697 A a).2.1] at this
    exact w697016 t (this.trans ((mul_le_mul_of_nonneg_left (w780697 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (w487574 t (by omega)))))
  · have : _ = _ := (w780697 A a).1
    rw [w810138.w814766]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * w040329 (τ y) - J (Fin g) ℝ * (w780697 A a).2.1
theorem w481204 (w456816 : w335350) (w292208 : w797037) : w572055 fun c _ D _ l _ _ B => ∀ y ∈ w409063 D (w093127 l), ∃ x ∈ w409063 D (w093127 l), ∃ Z ≤ (B + 2) ^ c, w467740 D Z x :=
  fun n g q => by
  obtain ⟨c, w456816⟩ := w456816 n
  obtain ⟨c', w292208⟩ := w292208 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 w456038 h y hy => ?_⟩
  obtain ⟨y, hy, w512847, -⟩ := w456816 D B n1 s1 w456038 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := w292208 D B n1 s1 w456038 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨w512847.1, fun a n => (w512847.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (w477217 w512847.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end w581521.w926680.R
