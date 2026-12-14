module
public import P.M19372
public import P.M13299
public import P.M22491
public import P.M93279
public import P.M06967
public import P.M73777
public import P.M02975
public import P.M12827

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem w259835 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ w698702 w (n : L) := by
  unfold w698702
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem w141015 (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : w698702 w ((x * y : ℕ) : L) = 0 ↔ w698702 w (x : L) = 0 ∧ w698702 w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : w698702 w ((x * y : ℕ) : L) = w698702 w (x : L) + w698702 w (y : L) := by
    unfold w698702
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := w259835 w x
  have := w259835 w y
  omega

omit [Fact p.Prime] in
private theorem w411871 (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : w698702 w ((6 * p * m : ℕ) : L) = 0) :
    w698702 w (6 * p : L) = 0 ∧ w698702 w (p : L) = 0 ∧ w698702 w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (w141015 w (by positivity) hm).1 h
  have h₃ := ((w141015 w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem w832951 {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem w116704 (τ : ℍ) : w891620 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem w365280 (f : Frame W p L) (w822623 : IntermediateField.adjoin ℚ {w420111 W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (w640087 : w891620 X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (w398492 : w698702 w (6 * p : L) = 0)
    (w462557 : 0 ≤ w698702 w (a (w420111 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (w573381 : (v : ZMod p) ≠ 0) (w182117 : (v : ZMod p) * k = u)
    (hw : w698702 w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact w573381 (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := w811755 w640087 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := w811755 (w116704 (f.τ a)) hv₀ p
  have hμ₁ : w668754 1 (f.τ a) = 1 := by simp [w668754]
  have w428092 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [w428092, one_mulVec] at hW₂
  have w970961 : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, w182117]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine w390517 f.ι w (f.τ a) (a (w420111 W)) (f.invariant a) w462557 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.w766872, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.w766872, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := w389702 f w w398492 s a w462557 hs k' (smul_ne_zero w573381 hv')
      rwa [hsab, w970961] at h
  have hμ := w431307 w640087
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine w087241 f w822623 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * w668754 X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * w668754 X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * w668754 X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem w844039 (f : Frame W p L) (w822623 : IntermediateField.adjoin ℚ {w420111 W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (w640087 : w891620 X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      w698702 w (6 * p * M : L) = 0 → 0 ≤ w698702 w (a (w420111 W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ w503992 ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := w640087.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have w251464 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), w698702 w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → w503992 (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have w557112 := w217445 f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, w251464, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have w988464 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, w988464, ?_⟩
    rw [w988464, Matrix.det_smul, Fintype.card_fin, w251464] at w557112
    exact w557112
  set N := X₀.det.natAbs with hN
  have w990699 : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have w291740 : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [w990699]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, w961853, hu2, w291978, w182117⟩ := w799213 k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd w961853 h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have w111784 : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at w182117
      exact mul_ne_zero hvp w111784 w182117
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have w846249 : 0 < V := Int.natAbs_pos.2 w961853.ne'
    have w315701 : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact w291978
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw w462557 hs hsab w890153
    have hw' : w698702 w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨w398492, hwp, w777156⟩ := w411871 w hp₀ (by positivity) hw'
    have w816475 := ((w141015 w hN₀.ne' (by positivity)).1 w777156).2
    obtain ⟨k, w988464, w053627⟩ := key w s hwp hs w890153
    have w058584 : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (w053627.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' w300309
      refine hab (w365280 f w822623 a b w640087 w s w398492 w462557 hs hsab w988464
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp w300309 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (w141015 w (by positivity) (by positivity)).2 ⟨hw', w816475⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ w315701
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have w534393 : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (w832951 hU₀ hUp)).mul_right
          (w832951 hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (w832951 w846249 w534393))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 w058584 with rfl | rfl
    · exact core u rfl w182117
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, w182117, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw w462557 hs hsab w890153
    have hw' : w698702 w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := w411871 w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, w053627⟩ := key w s hwp hs w890153
    exact hk₀ ⟨k, w053627⟩

end w387988.v622112
