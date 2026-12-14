module
public import P.M00728
public import P.M35996
public import P.M64585

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w439130.V.w618655 w439130.V.w564828 w439130.V.v651840 w439130.V.w564828.w501200.w249883 Matrix

section w991617
variable {τ K : Type} [Field K]

private theorem w968506 (y : τ → K) {a a' : ℕ} {x : K} (h : w854558 a y x)
    (ha : a ≤ a') : w854558 a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem w568469 (y : τ → K) : w854558 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end w991617

variable {G : ℕ → ℕ}

private theorem w608180 (hL : v074912.v602443 G) (hG : w767388 G) (E : w198150) {a : ℕ} (ha : G 1 ≤ a) :
    w854558 a E.y 0 ∧ w854558 a E.y 1 := by
  have h0 := w568469 E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨w968506 E.y h0 ((hG.v269580 1).trans_le ha).le, w968506 E.y h1 ha⟩

private theorem w386523 (hL : v074912.v602443 G) (hG : w767388 G) (E : w198150) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (w254759 : w854558 a E.y 0 ∧ w854558 a E.y 1)
    (hM : ∀ i j, w854558 a E.y (M i j)) (i j : Fin n) :
    w854558 (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : w854558 (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [w254759.2, w254759.1]
    · exact hM k l
  have w557112 : w854558 (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ w557112 w557112).2.2.2.1
  have w322553 := w968506 E.y hadj (hG.v269580 (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv w322553).2.1

private theorem w912863 (X : w289150) {g : ℕ} (hS : X.v074912 g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem w658022 (hL : v074912.v602443 G) (hG : w767388 G) (X : w289150) {g : ℕ}
    (hS : X.v074912 g) (a : Fin X.s) {x : X.K} (hx : w854558 g X.y x) :
    w854558 (G (G g)) X.y (X.D a x) := by
  let E : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := w912863 X hS
  have w439582 : Fintype.card E.τ ≤ G g := hcard.trans (hG.v269580 g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨w439582, w439582, fun l => ?_⟩
    (w968506 X.y hx (hG.v269580 g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have w254759 := w608180 hL hG E (hG.1 hg)
  change w854558 (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact w254759.1
  · change w854558 (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [w254759.2, w254759.1]

private theorem w290618 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [w562978, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem w379107 {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have w908846 : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [w908846]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem w430925 : w212915 := by
  intro dual w601425 G G' w922230 hL X g hS
  have hG := w922230.1
  let E : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := w912863 X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have w974735 : ∀ {x : X.K} (i : ℕ), i ≤ 99 → w854558 (G^[i] g) X.y x →
      w854558 (G' g) X.y x :=
    fun i hi hx => w968506 X.y hx (w922230.le le_rfl hi)
  refine ⟨fun ξ hξ w557112 => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := w557112
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : w771384 X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [w562978]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [w562978, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have w218222 : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have w258240 : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (w218222 j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, w290618 D ξ ξ w218222 w258240, fun c i => ?_⟩
    have w107972 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [w107972]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have w023342 : ∀ a i, w854558 (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have w838079 := w658022 hL hG X hS a (hξ i)
      have w474137 := w968506 X.y (hξ i) (hG.w016201 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ w474137 w474137).2.2.2.1
      have w130341 := w968506 X.y w838079 (hG.v269580 _).le
      have := (hL.1 E (G (G (G g))) _ _ w130341 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have w254759 := w608180 hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.w016201 3 (G g)))
    exact w974735 7 (by norm_num) (w386523 hL hG E M (hsg.trans (hG.w016201 4 g)) w254759 w023342 c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases w794563 : k = l
      · subst w794563
        simpa using h
      · have w713276 : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => w794563 (hind.injective (congrArg Subtype.val e))
        simpa [w794563, w713276] using h
    have w354342 := w601425 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have w003307 : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (w354342 (F k) (hD'.1 _))
      simp only [w562978] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := w379107 N P w003307
    have w630752 : Function.Injective R := by
      intro r₁ r₂ h
      by_contra w713276
      exact hR (det_zero_of_row_eq w713276 (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R w630752
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have w378312 : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [w562978]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, w378312⟩, fun k x hx => ?_,
      w290618 D t 1 (fun _ => one_ne_zero) (by simpa using w378312), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [w562978]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [w562978]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have w107972 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, w630752.eq_iff]
        rw [w107972]
        have w023342 : ∀ r l, w854558 (G (G g)) X.y (Q r l) := fun r l =>
          w658022 hL hG X hS (R r) (ht l)
        have w254759 := w608180 hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.v269580 _).le)
        exact w974735 5 (by norm_num)
          (w386523 hL hG E Q ((hbs.trans hsg).trans (hG.w016201 2 g)) w254759 w023342 k r₀)
      · simp only [not_exists] at h
        have w107972 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [w562978]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [w107972]
        exact w968506 X.y (w568469 X.y)
          (w922230.le (i := 0) hg1 (by norm_num))

end w439130.V.w214750.w772755
