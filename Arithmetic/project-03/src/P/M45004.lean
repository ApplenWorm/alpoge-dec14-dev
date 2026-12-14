import P.M96529

namespace w595962

open w242173.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : w529675 (Fin g) 2 → w529675 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w243825 (g M : ℕ) : Fintype.card (w529675 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem w360971 (g : ℕ) : Fintype.card (w529675 (Fin g) 2) = 4 ^ g := by
  rw [w243825, pow_mul]; norm_num

theorem w397813 (hM : M ≠ 0) (hN : N ∣ M) (b : w529675 (Fin g) N) : v154270 M (v749107 b) 0 := by
  simpa using (w642523 0 b).v873494 hM hN

theorem w642606 {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : w529675 (Fin g) M, ρ (v749107 b) = ρ' (v749107 b))
    (h' : ∀ b : w529675 (Fin g) N, ρ (a + v749107 b) = ρ' (a + v749107 b)) : v220501 N M a χ ρ = v220501 N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [v220501, h, h']

theorem w618230.w891620.w212198 (hP : w824741) (w976298 : w421579 Ω) (w492681 : w421579 Ω') (h : γ.w891620 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ v220501 N M a χ (w324956 Ω) = c • v220501 N M a χ (γ.w733528 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : w324956 Ω a none = c * γ.w733528 Ω' a none := by
    rw [(hP g Ω w976298 a).1, hT, w618230.w733528, (hP g Ω' w492681 _).1, mul_assoc]
  refine ⟨c ^ w561475 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [v220501, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [v220501, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, w360971, w561475, w183200]
    ring
  · have h₁ : (of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 Ω' (a + v749107 (I i)) j).det =
        (∏ i, ex (sym (v749107 (I i)) a)) * ((∏ i, γ.phase (a + v749107 (I i))) *
          v615937 Ω' fun i => γ.map (a + v749107 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← w304798]
      simp only [w618230.w733528, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + v749107 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [v220501, Pi.smul_apply, smul_eq_mul]
    rw [h₁, w304798 Ω (fun i => ex (sym (v749107 (I i)) a)) fun i => a + v749107 (I i), h₀, w561475, w183200]
    simp only [mul_pow, h₂]
    ring

theorem w618230.w084924 (hP : w824741) (γ : w618230 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : v154270 M a 0) :
    ∃ (b : w529675 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, w421579 Ω → ∀ j, γ.w733528 Ω a j = η * w324956 Ω (v749107 b) j := by
  obtain ⟨l, rfl⟩ := w109969.1 ha
  obtain ⟨b, hb⟩ := (((γ.w819990 _ _ _).2 ha).trans (γ.map_zero.v873494 hM h₂.two_dvd)).w828406 hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.w083027 hP
  refine ⟨b, γ.phase (v422919 M l) * η, ?_, fun Ω w976298 j => by rw [w618230.w733528, h Ω w976298, mul_assoc]⟩
  rw [mul_pow, γ.w033751 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (w397813 hM dvd_rfl b), one_pow]

theorem w014242 (hP : w824741) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : v154270 M a 0)
    (χ : w529675 (Fin g) 2 → w529675 (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → w618230 (Fin g)),
      Fintype.card S ≤ w310339 g M ∧ (∀ s, (δ s).v223920) ∧ ∀ γ : w618230 (Fin g), γ.v223920 → ∃ s, ∀ Ω, w421579 Ω →
        v220501 N M a χ (γ.w733528 Ω) = v220501 N M a χ ((δ s).w733528 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : w529675 (Fin g) M ⊕ w529675 (Fin g) N → V (Fin g) := Sum.elim v749107 fun b => a + v749107 b
  have hp : ∀ x, v154270 M (p x) 0 := by
    rintro (b | b)
    · exact w397813 hM dvd_rfl b
    · exact ((w642523 a b).v873494 hM hN).trans ha
  let w645446 (γ : w618230 (Fin g)) (κ : w529675 (Fin g) M ⊕ w529675 (Fin g) N → w529675 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, w421579 Ω → ∀ j, γ.w733528 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * w324956 Ω (v749107 (κ x).1) j
  have hc (γ : w618230 (Fin g)) : ∃ κ, w645446 γ κ := by
    choose b η hη h using fun x => γ.w084924 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω w976298 j => by rw [h x Ω w976298, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : w618230 (Fin g), γ.v223920 ∧ w645446 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, w243825, w243825, Fintype.card_fin, w310339]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : w618230 (Fin g), γ.v223920 ∧ w645446 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (w976298 : w421579 Ω) (x) : γ.w733528 Ω (p x) = he.choose.w733528 Ω (p x) :=
      funext fun j => (hκ x Ω w976298 j).trans (he.choose_spec.2 x Ω w976298 j).symm
    exact ⟨⟨κ, he⟩, fun Ω w976298 => w642606 (fun b => key Ω w976298 (.inl b)) fun b => key Ω w976298 (.inr b)⟩

theorem w789281 (hB : w449432) (hM : M ≠ 0) (hR : R ≠ 0) (h : w034953 (1 / R) Ω) :
    ‖v220501 N M a χ (γ.w733528 Ω)‖ ≤ w345416 g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with w332491
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have w908846 (a j) : ‖γ.w733528 Ω a j‖ ≤ B := by
    rw [w618230.w733528, norm_mul, γ.w814037, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have w860498 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have w618193 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ w860498 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have w573381 : (w345416 g M R : ℝ) = T ^ w561475 g := by
    rw [w345416, hT, w332491]
    push_cast
    rfl
  rw [w573381]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [v220501, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((w908846 _ _).trans w618193) _
  · have hp : ‖∏ c, γ.w733528 Ω (v749107 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← w360971, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (w908846 _ _).trans w618193
    rw [v220501, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * w183200 g + 1) := by
          gcongr
          exact (w908846 _ _).trans w618193
      _ = _ := by rw [w561475, w183200]; ring
  · have hd : ‖(of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 Ω (a + v749107 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 Ω (a + v749107 (I i)) j) fun i j => by
          change ‖ex (sym (v749107 (I i)) a) * γ.w733528 Ω (a + v749107 (I i)) j‖ ≤ B
          rw [norm_mul, w845024, one_mul]
          exact w908846 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans w618193
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 Ω (a + v749107 (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [v220501, norm_mul, norm_pow]
    calc _ ≤ T ^ w183200 g * T := by
          gcongr
          exact (w908846 _ _).trans w618193
      _ ≤ _ := by
          rw [← pow_succ, w561475]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (w183200 g)])

theorem w769579.w512601 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (w976298 : Ω ∈ F) (γ : w618230 (Fin g)) : ∃ b : w529675 (Fin g) M, 1 / 2 ≤ ‖γ.w733528 Ω (v749107 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω w976298
  obtain ⟨b, hb⟩ := γ.w936063 hM h₂ (w397813 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.w083027 hP
  refine ⟨b, ?_⟩
  rwa [w618230.w733528, norm_mul, γ.w814037, one_mul, hj Ω (h.w499241 Ω w976298), norm_mul, hη, one_mul,
    (hP g Ω (h.w499241 Ω w976298) _).1]

theorem w769579.w500027 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (w976298 : Ω ∈ F) : 1 ≤ 2 ^ w561475 g * ‖v220501 N M a χ (γ.w733528 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.w512601 hP hM h₂ hN w976298 γ
  have h₁ := norm_le_pi_norm (v220501 N M a χ (γ.w733528 Ω)) (.inl b)
  rw [v220501, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ w561475 g * (1 / 2) ^ w561475 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end w595962
