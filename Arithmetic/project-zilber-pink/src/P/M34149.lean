import P.M84997
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem w049528 {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • w871141 A)ᵀ * w871141 Ω * ((D : ℂ)⁻¹ • w871141 A) = w871141 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← w425287, ← map_mul, ← map_mul, hA, w946478,
    smul_smul, smul_smul]
  convert one_smul ℂ (w871141 Ω); push_cast; field_simp
theorem w011361 (h : w042895 Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * w871141 Ω * a = w871141 Ω) :
    (-(w871141 Ω * aᵀ * w871141 Ω)) * a = 1 ∧ a * (-(w871141 Ω * aᵀ * w871141 Ω)) = 1 := by
  have : (-(w871141 Ω * aᵀ * w871141 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (w871141 Ω), mul_assoc (w871141 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem w484738 {A B : Matrix ι ι ℤ} (h : w871141 A = w871141 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem v233583 {χ₁ χ₂ w426847 w586010 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' w426446 : Matrix ι ι ℝ} {w700772 w938284 w036907 w059693 : (ι → ℂ) → ℂ}
    {u₁ w188269 : ℕ → Matrix ι ι ℤ} (D₁ : w194980 Ω χ₁ J₁ w700772) (D₂ : w194980 Ω χ₂ J₂ w938284) (D₁' : w194980 Ω w426847 J₁' w036907)
    (D₂' : w194980 Ω w586010 w426446 w059693) (h₁ : w568688 Ω σ w700772 w036907 u₁) (h₂ : w568688 Ω σ w938284 w059693 w188269)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (w513829 : w093127 A * J₁ = J₂ * w093127 A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → w217210 N (w188269 N * A) (B * u₁ N)) ∧
      w093127 B * J₁' = w426446 * w093127 B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := w049528 hD hA
  set a := (D : ℂ)⁻¹ • w871141 A with w437290
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨w674330, w399631⟩ := w011361 hF ha
  have w977891 : -(w871141 Ω * aᵀ * w871141 Ω) = (D : ℂ)⁻¹ • w871141 A' := by
    simp [w437290, hA', w425287]
  rw [w977891] at w674330 w399631
  have w732227 : A * A' = ((D : ℤ) ^ 2) • 1 := w484738 (by
    rw [map_mul, w946478, map_one, ← w399631, w437290, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • w871141 A' with w841201
  have ha' : a'ᵀ * w871141 Ω * a' = w871141 Ω := by
    calc a'ᵀ * w871141 Ω * a' = (a * a')ᵀ * w871141 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [w399631]; simp
  have w112085 : a * v708981 J₁ = v708981 J₂ * a := by
    rw [w437290, smul_mul_assoc, mul_smul_comm, ← w779682, ← map_mul, ← map_mul, w513829]
  have w459035 : a' * v708981 J₂ = v708981 J₁ * a' := by
    rw [← mul_one (a' * _), ← w399631, ← mul_assoc, mul_assoc a', ← w112085, ← mul_assoc, w674330, one_mul]
  have hp := D₂.proj (w870706 ha' w459035 D₁.w499379) (fun h => D₁.ne (funext fun y => by
      simpa [w674330] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ w684624 (((2 * D : ℕ) : ℤ) • m) = w684624 (A' *ᵥ m + A' *ᵥ m) := by
      rw [w959317, w841201, mulVec_smul, smul_mulVec, smul_smul, w313727, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [w284096 ha', this, D₁.law, D₁.w871555, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := w770267 (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : w276576 (a' *ᵥ x) := by rw [w841201, smul_mulVec]; exact (hx.mul _).v964276 hD
    convert h₁.w915762 D₁' hq using 2
    rw [w284096 ha', mulVec_mulVec, w674330, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.v308409 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.v308409 D₂'
  obtain ⟨κ, hκ, w573381⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => w188269 N * A * w₁ N
  have w555095 : ∀ N N', 0 < N' → N ∣ N' → w217210 N (b N) (b N') := fun N N' h h' => w545402.2 (by
    simp only [b, map_mul, w545402.1 (h₂.w555095 N N' h h'), w545402.1 (m₁.w555095 N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ w091238 ι →
      κ * w059693 (w871141 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 w915672 t ht => by
    have w378312 : (N : ℂ) • (D : ℂ) • t ∈ w091238 ι := by rw [smul_comm]; exact w841239 D ht
    have e1 := (hrel N N' c1 c2 w915672 _ (w866382 (w₁ N') w378312)).1
    obtain ⟨v, hv', e⟩ := (w545402.2 (by simpa using (hw₁ N' c2).2) : w217210 N' (u₁ N' * w₁ N') 1).w507286 w915672 w378312
    rw [mulVec_mulVec _ (w871141 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 w915672 _ w378312).2 v hv'] at e1
    have e2 := w573381 N N' c2 w915672 _ (w866382 A (w866382 (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, w437290, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have w568790 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.v046139 w555095 (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (w449390 (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.w655533 (w276576.mul ⟨N, hN, ht⟩ _).v153280 (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.v964276 hD).v964276 hD
      refine ⟨_, w276576.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : w217210 n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := w545402.2 (by
        rw [map_mul, ← w545402.1 (w555095 n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (w687699 n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (w687699 n A), ← map_mul _ A, w732227, w105036,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, w573381, e⟩ := this.v821038 (e := 1) (N := n) (by simp) hz
      rw [w946478, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert w573381 using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → w217210 N (w188269 N * A) (B * u₁ N) := fun N hN => w545402.2 (by
    rw [map_mul _ B, w545402.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := w899560 fun N hN => w545402.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := w873483 hN (e₁.symm.trans e₂)
    rw [w545402, map_mul, map_mul, w851513, w105036] at c₁ c₂
    have c₃ := congrArg (w687699 N) hA
    rw [map_mul, map_mul, w851513, w105036] at c₃ ⊢
    rw [w545402.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize w687699 N (u₁ N) = U at *
    generalize w687699 N (w188269 N) = V at *
    generalize w687699 N (w₁ N) = W at *
    generalize w687699 N A = X at *
    generalize w687699 N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := w049528 hD hBs
  set β := (D : ℂ)⁻¹ • w871141 B with w675720
  have w264725 : ∀ y, κ * w059693 (β *ᵥ y) = G y := by
    refine w932335.v867707 ((w090922 κ).mul (by simpa using D₂'.w499379.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.v964276 hD
    have ht' := w449390 (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, w573381, e⟩ := (hB _ c).w507286 dvd_rfl ht'
    rw [w675720, smul_mulVec, ← mulVec_smul, e, D₂'.w443008 (w866382 _ ht') w573381,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have w118788 : ∀ p q, v407895 Ω (w871141 B *ᵥ (v708981 J₁' *ᵥ p + I • p)) (v708981 w426446 *ᵥ q + I • q) = 0 := fun p q => by
    refine v224196 hF D₂'.ne (fun c y => ?_) (D₂'.w499379.2 _ (w600464 D₂'.sq q))
    set v := (c * D) • (v708981 J₁' *ᵥ p + I • p) with w624778
    have e1 : c • w871141 B *ᵥ (v708981 J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [w675720, w624778, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(w871141 Ω * βᵀ * w871141 Ω) *ᵥ y, by rw [mulVec_mulVec, (w011361 hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [w624778, mulVec_smul, w600464 D₁'.sq, smul_comm]) z
    rw [← w264725, ← w264725, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, w550969, hβ]; rfl
  have w976298 : w093127 Ω * w093127 Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (w093127 B * J₁')ᵀ * w093127 Ω + (w093127 B)ᵀ * (w093127 Ω * w426446) = 0 := by
    ext i j
    have := congrArg im (w118788 (v054026 (Pi.single i 1)) (v054026 (Pi.single j 1)))
    rw [← w779682 B, mulVec_add, mulVec_smul] at this
    simp only [w647910, w537553, w830697, w201544, w163786, v407895, ← w779682 Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, v054026, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * w093127 Ω) h3
  simp only [mul_assoc, w976298, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 w546083 : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem w318816 (n : ℤ) (X : Matrix ι ι ℤ) : w093127 (n • X) = (n : ℝ) • w093127 X := by
  ext i j; rw [w610740, Matrix.smul_apply, Matrix.smul_apply, w610740]; simp
theorem w132004 {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (w093127 S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, w093127, ← RingHom.map_det]; simpa using h
theorem w669356 (D₁ : w194980 Ω χ J Θ) (D₁' : w194980 Ω χ' J' w223361) (h : w568688 Ω σ Θ w223361 u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (w513829 : w093127 t * J = J * w093127 t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → w217210 N (u N * (Δ • t)) (T * u N)) ∧ w093127 T * J' = J' * w093127 T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have w769255 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have w593578 : w093127 P * J = J * w093127 P := by simp only [hP, map_add, w318816, map_one, add_mul, mul_add, w513829]; simp
  have w430135 : w093127 Q * J = J * w093127 Q := by simp only [hQ, map_sub, w318816, map_one, sub_mul, mul_sub, w513829]; simp
  obtain ⟨B, -, hB, w517688⟩ := v233583 D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((w132004 hδ).mul_right_cancel (by
      rw [mul_assoc, ← w430135, ← mul_assoc, mul_assoc J, ← map_mul, w769255, w318816, smul_mul_assoc, mul_smul_comm, w593578]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (w687699 N (u N) * ((c : ZMod N) • 1 + w687699 N t)) =
      w687699 N B * w687699 N (u N) * ((c : ZMod N) • 1 - w687699 N t) := fun N hN => by
    have e1 := congrArg (w687699 N) w769255
    have e2 := w545402.1 (hB N hN)
    simp only [map_mul, w105036, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have w612204 : ∀ N, w687699 N S = ((D : ℤ) : ZMod N) • 1 + w687699 N B := fun N => by rw [hS, map_add, w105036, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.v308409 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := w037051 fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : w687699 N S * (w687699 N (u N) * ((c : ZMod N) • 1 - w687699 N t)) = ((2 * c * D : ℤ) : ZMod N) • w687699 N (u N) := by
        rw [w612204, add_mul, ← mul_assoc (w687699 N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * w687699 N (w N)).det) e1
      have w694113 : (w687699 N S).det = 0 := by rw [w687699, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, w694113, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => w545402.2 ?_, (w132004 hΔ).mul_left_cancel ?_⟩
  · have e1 : w687699 N S * (w687699 N (u N) * w687699 N t) = w687699 N (c • (B - (D : ℤ) • 1)) * w687699 N (u N) := by
      have := hE N hN
      simp only [w612204, w105036, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, w105036,
      w105036, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : w093127 S * J' = J' * w093127 S := by simp only [hS, map_add, w318816, map_one, add_mul, mul_add, w517688]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, w318816, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      w517688]
theorem w568688.v227210 (h : w568688 Ω σ Θ w223361 u) : w568688 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => w223361 (y ∘ .inl) * w223361 (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, w573381⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.w555095 N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (w871141 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = w871141 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, w899086]
    have e2 : (w871141 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = w871141 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, w899086]
    rw [map_mul, e1, e2, w573381 N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      w573381 N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem w575631 (D₁ : w194980 Ω χ J Θ) (D₁' : w194980 Ω χ' J' w223361) (h : w568688 Ω σ Θ w223361 u) {φ : Matrix ι ι ℤ}
    (w513829 : w093127 φ * J = J * w093127 φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → w217210 N (u N * (Δ • φ)) (T * u N)) ∧ w093127 T * J' = J' * w093127 T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, w093127 (fromBlocks a b c d) = fromBlocks (w093127 a) (w093127 b) (w093127 c) (w093127 d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have w976298 : w093127 Ω * w093127 Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * w093127 Ω = -(w093127 Ω * Jᵀ) := by
    have := congrArg (fun X => w093127 Ω * X * w093127 Ω) a1
    simp only [← mul_assoc, w976298, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (w093127 Ω), w976298] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := w669356 D₁.v227210 D₁'.v227210 h.v227210 (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have w747348 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.w313531, mul_assoc, D₁.form.sq]
      have w583709 : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, w747348, w583709, fromBlocks_zero]) (by
      have w747348 : w093127 (Ω * φᵀ * Ω) * J = J * w093127 (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, w596012, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (w093127 Ω), mul_assoc (w093127 Ω) Jᵀ, ← transpose_mul, ← transpose_mul, w513829]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, w747348, w513829])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem w568688.trans {σ' : ℂ ≃+* ℂ} (h : w568688 Ω σ Θ w223361 u) (h' : w568688 Ω σ' w223361 w546083 u') :
    w568688 Ω (σ.trans σ') Θ w546083 fun N => u' N * u N := by
  obtain ⟨κ, hκ, w573381⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => w545402.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, w545402.1 (h.w555095 N N' a b), w545402.1 (h'.w555095 N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, w137244 a', Int.cast_mul, mul_div_assoc]
    · simp only [w545402, map_mul, w851513, w105036, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (w687699 N Ω), ← mul_assoc (w687699 N (u' N))ᵀ, ← mul_assoc (w687699 N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, w573381 N N' a b y hy, map_mul, hv' N N' a b _ (w866382 _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem w938955 (D₁ : w194980 Ω χ J Θ) (D₁' : w194980 Ω χ' J' w223361) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (w513829 : w093127 γ * J = J' * w093127 γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * w223361 (w871141 γ *ᵥ y) := by
  have ha : (w871141 γ)ᵀ * w871141 Ω * w871141 γ = w871141 Ω := by rw [← w425287, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (w870706 ha (by rw [← w779682, ← map_mul, ← map_mul, w513829]) D₁'.w499379) fun m =>
    funext fun y => by rw [w284096 ha, w313727, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (w011361 D₁.form ha).2, -mul_neg] using congrFun hc ((-(w871141 Ω * (w871141 γ)ᵀ * w871141 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show w223361 (w871141 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem w014184 (D₁ : w194980 Ω χ J Θ) (D₁' : w194980 Ω χ' J' w223361) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, w276576 y → Θ y = κ * w223361 (w871141 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (w871141 γ)ᵀ * w871141 Ω * w871141 γ = w871141 Ω := by rw [← w425287, ← map_mul, ← map_mul, hγ]
  have h' := D₁.w499379.1.v867707 ((w090922 κ).mul (by simpa using D₁'.w499379.1.comp (w871141 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + w684624 m)
  rw [mulVec_add, w313727, D₁.w640621, D₁'.w640621, ← w313727, w550969, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (w714227 _) (mul_right_cancel₀ hy this)).symm
theorem w198603 {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * w223361 (w871141 γ *ᵥ y)) :
    w568688 Ω (RingEquiv.refl ℂ) Θ w223361 fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => w545402.2 rfl, fun N _ => ⟨1, by simp, w545402.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end w810138.w994896
