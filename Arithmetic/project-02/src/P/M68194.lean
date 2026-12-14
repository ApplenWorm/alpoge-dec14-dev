module
public import P.M30898
public import P.M72239
public import P.M77689
public import P.M90978

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w713173
open w351061 w439130.V w439130.V.w618655

def w370094 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem w498775 (ext : w850248.w469660) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hT : w798481.w360299 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.w107538 c w) := by
  classical
  have w703352 := (w850248.v791290.w831726 _).2 (w435990 hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.w107538 c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.w107538 c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.w107538 c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.w107538 c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) w703352 d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v w573381
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 w573381
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem w092928 (dual : w850248.w248227) (ext : w850248.w469660)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨w387423, -, w296089⟩ := dual M ⊥ ι ξ ((w850248.v791290.w831726 ξ).2 hξ)
  have w218222 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • w387423 j
  have w947574 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * w387423 j (ξ k) = _
    rw [w296089]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, w947574, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((w850248.v791290.w831726 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, w850248.v791290.w268920, sub_eq_zero]
      simp_rw [w947574]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (w218222 k)]
  conv_lhs => rw [hsum]
  rw [w850248.v791290.w268920]

theorem w662375 (ext : w850248.w469660) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hT : w798481.w360299 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (w370094 F w).det = algebraMap P.K L (P.w965591 w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (w370094 F (P.x ∘ T)).det := by
  have h : w370094 F w = (algebraMap P.K L).mapMatrix (w329409.w461013.w146596 P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * w370094 F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, w370094, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      w329409.w461013.w146596, Function.comp_apply]
    rw [w498775 ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem w487645 {P : Pair} (u : Fin P.n → P.K) (hu : P.w965591 u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (w329409.w461013.w586702 P u l a))
    (w : Fin P.n → P.K) :
    (w370094 D w).det = algebraMap P.K L (P.w965591 w / P.w965591 u) := by
  have h : w370094 D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => w329409.w461013.w586702 P u i (w l) / w l) := by
    ext l i
    simp [w370094, hD, map_div₀]
  rw [h, ← RingHom.map_det, w329409.w461013.w568049 P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem w340364 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    w370094 D w = w370094 F w * w370094 D ξ := by
  ext a l
  simp only [w370094, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end w439130.v875870.w604267.w713173
