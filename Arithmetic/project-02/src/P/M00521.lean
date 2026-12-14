import P.M91664

section

open w403962.w732699
namespace w595962

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : w340506 (Fin g)}
  {χ : v892385 (Fin g) 2 → v892385 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w451824 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    v422919 n (l + l') = v422919 n l + v422919 n l' := by
  rw [v422919, w340534, smul_add, v422919, v422919]

private theorem w569030 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v422919 n (-l) = -v422919 n l := by
  ext <;> simp [v422919, w099752]

private theorem w601741 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : v892385 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = w881019 b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := w158364 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show w881019 (0 : v892385 (Fin g) N) = 0 by
      ext <;> simp [w881019], zero_add]⟩

theorem v154270.symm (h : v154270 N a a') : v154270 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [w569030, ← hl, neg_sub]⟩

theorem v154270.v873494 (hM : M ≠ 0) (hN : N ∣ M) (h : v154270 N a a') : v154270 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, v422919, v422919, w896139, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem w726796 (a : w340506 (Fin g)) (b : v892385 (Fin g) N) :
    v154270 N (a + w680086 b) a := by
  exact ⟨w881019 b, by
    rw [add_sub_cancel_left, w881204, v422919]⟩

theorem w109969 : v154270 N a 0 ↔ ∃ l, a = v422919 N l := by
  simp only [v154270, sub_zero]

theorem v154270.w033163 (hN : N ≠ 0) (h : v154270 N a' a) :
    ∃ b : v892385 (Fin g) N, v154270 1 a' (a + w680086 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := w601741 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, w881204, v422919, v422919, w340534,
    w896139, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem w618230.w033163 (γ : w618230 (Fin g)) (a : w340506 (Fin g)) (hN : N ≠ 0)
    (b : v892385 (Fin g) N) :
    ∃ b' : v892385 (Fin g) N, v154270 1 (γ.map (a + w680086 b'))
      (γ.map a + w680086 b) := by
  have h : v154270 N (γ.map (γ.map.symm (γ.map a + w680086 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact w726796 _ _
  obtain ⟨b', hb⟩ := ((γ.w819990 _ _ _).1 h).w033163 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.w819990 _ _ _).2 hb.symm⟩

theorem w618230.w762899 (γ : w618230 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : v154270 M a 0) :
    ∃ b : v892385 (Fin g) M, v154270 1 (γ.map (w680086 b)) a := by
  have h' : v154270 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.v873494 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.w819990 _ _ _).1 h').w033163 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.w819990 _ _ _).2 hb.symm⟩

theorem v154270.w774935 (hP : w824741) (h : v154270 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, v154270 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, w021954 Ω → ∀ j,
      w767398 Ω a' j = η * w767398 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [v422919, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω w976298 j => hm ▸ (hP g Ω w976298 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, w244397, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := w109969.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have w918091 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [w244397, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), v422919, w478646,
        w699023]
    congr 1
    push_cast
    field_simp

theorem w325140 (hP : w824741) (w976298 : w021954 Ω) {A A' : Option (Fin g) →
    w340506 (Fin g)}
    (h : ∀ i, v154270 1 (A i) (A' i)) : ‖v615937 Ω A‖ = ‖v615937 Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).w774935 hP
  have h3 : v615937 Ω A = (∏ i, η i) * v615937 Ω A' := by
    simp only [v615937, h2 _ Ω w976298]
    exact det_mul_column η _
  simp [h3, h1]

theorem w299573 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → w340506 (Fin g)) :
    (of fun i j => η i * w767398 Ω (A i) j).det = (∏ i, η i) * v615937 Ω A := by
  exact det_mul_column η _

theorem w726714 (t : ℝ) : ‖w244397 t‖ = 1 := by
  rw [w244397, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem w769579.w804374 (hP : w824741) (hA : w038650) (h : w769579 N R F)
    (hN : N ≠ 0)
    (w976298 : w021954 Ω) (a : w340506 (Fin g)) :
      ∃ I : Option (Fin g) → v892385 (Fin g) N, (v615937 Ω fun i =>
      a + w680086 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω w976298
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' w976298 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.w033163 a hN (I i)
  rw [← w325140 hP (h.w499241 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + w680086 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.w814037 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem w769579.w751606 (hP : w824741) (hA : w038650) (h : w769579 N R F)
    (hN : N ≠ 0) :
    v924004 g N := by
  intro Ω w976298 a h0
  obtain ⟨I, hI⟩ := h.w804374 hP hA hN w976298 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => w232323 _) hI
    ((w299573 Ω (fun i => w244397 (w040172 (w680086 (I i)) a)) fun i =>
      a + w680086 (I i)).symm.trans (congrFun h0 I))

theorem w501563 (hP : w824741) (hC : w775907) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (w976298 : w021954 Ω) :
    ∃ χ : v892385 (Fin g) 2 → v892385 (Fin g) M, w134742 χ ∧ ∀ c,
      w498431 Ω (w680086 (χ c)) ≠ 0 := by
  have key (c : v892385 (Fin g) 2) :
    ∃ b : v892385 (Fin g) M, v154270 2 (w680086 b) (v422919 4 (w881019 c)) ∧
    w498431 Ω (w680086 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω w976298 (v422919 4 (w881019 c))
    obtain ⟨b, hb⟩ := ((ha.v873494 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((w109969.2 ⟨_, rfl⟩).v873494 hM h₄)).w033163 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.w774935 hP
    refine ⟨b, (hb.symm.v873494 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω w976298 a).1, hη Ω w976298, (hP g Ω w976298 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := w109969.1 hq
  obtain ⟨c, l', rfl⟩ := w601741 two_ne_zero l
  refine ⟨c, (h1 c).trans (v154270.symm ⟨l', ?_⟩)⟩
  rw [w451824, add_sub_cancel_left, v422919, v422919, w896139, smul_smul]
  norm_num

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : w340506 (Fin g)}
  {χ : v892385 (Fin g) 2 → v892385 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w243825 (g M : ℕ) : Fintype.card (v892385 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem w360971 (g : ℕ) : Fintype.card (v892385 (Fin g) 2) = 4 ^ g := by
  rw [w243825, pow_mul]; norm_num

theorem w032708 (hM : M ≠ 0) (hN : N ∣ M) (b : v892385 (Fin g) N) :
    v154270 M (w680086 b) 0 := by
  simpa using (w726796 0 b).v873494 hM hN

theorem w642606 {ρ ρ' : w340506 (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : v892385 (Fin g) M, ρ (w680086 b) = ρ' (w680086 b))
    (h' : ∀ b : v892385 (Fin g) N,
      ρ (a + w680086 b) = ρ' (a + w680086 b)) :
      v220501 N M a χ ρ = v220501 N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [v220501, h, h']

theorem w618230.w891620.w212198 (hP : w824741) (w976298 : w021954 Ω) (w492681 : w021954 Ω')
    (h : γ.w891620 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ v220501 N M a χ (w767398 Ω) = c • v220501 N M a χ (γ.w733528 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : w340506 (Fin g)) : w767398 Ω a none = c * γ.w733528 Ω' a none := by
    rw [(hP g Ω w976298 a).1, hT, w618230.w733528, (hP g Ω' w492681 _).1, mul_assoc]
  refine ⟨c ^ w561475 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [v220501, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [v220501, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, w360971, w561475, w183200]
    ring
  · have h₁ : (of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω'
      (a + w680086 (I i)) j).det =
        (∏ i, w244397 (w040172 (w680086 (I i)) a)) * ((∏ i,
          γ.phase (a + w680086 (I i))) *
          v615937 Ω' fun i => γ.map (a + w680086 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← w299573]
      simp only [w618230.w733528, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + w680086 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [v220501, Pi.smul_apply, smul_eq_mul]
    rw [h₁, w299573 Ω (fun i =>
      w244397 (w040172 (w680086 (I i)) a)) fun i => a + w680086 (I i),
        h₀, w561475, w183200]
    simp only [mul_pow, h₂]
    ring

theorem w618230.w084924 (hP : w824741) (γ : w618230 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : v154270 M a 0) :
    ∃ (b : v892385 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, w021954 Ω → ∀ j,
      γ.w733528 Ω a j = η * w767398 Ω (w680086 b) j := by
  obtain ⟨l, rfl⟩ := w109969.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.w819990 _ _ _).2 ha).trans (γ.map_zero.v873494 hM h₂.two_dvd)).w033163
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.w774935 hP
  refine ⟨b, γ.phase (v422919 M l) * η, ?_, fun Ω w976298 j => by rw [w618230.w733528, h Ω w976298, mul_assoc]⟩
  rw [mul_pow, γ.w033751 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (w032708 hM dvd_rfl b), one_pow]

theorem w014242 (hP : w824741) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : v154270 M a 0)
    (χ : v892385 (Fin g) 2 → v892385 (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → w618230 (Fin g)),
      Fintype.card S ≤ w310339 g M ∧ (∀ s, (δ s).v223920) ∧ ∀ γ : w618230 (Fin g), γ.v223920 →
        ∃ s, ∀ Ω, w021954 Ω →
        v220501 N M a χ (γ.w733528 Ω) = v220501 N M a χ ((δ s).w733528 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : v892385 (Fin g) M ⊕ v892385 (Fin g) N → w340506 (Fin g) :=
    Sum.elim w680086 fun b => a + w680086 b
  have hp : ∀ x, v154270 M (p x) 0 := by
    rintro (b | b)
    · exact w032708 hM dvd_rfl b
    · exact ((w726796 a b).v873494 hM hN).trans ha
  let w645446 (γ : w618230 (Fin g)) (κ : v892385 (Fin g) M ⊕ v892385 (Fin g) N →
    v892385 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, w021954 Ω → ∀ j, γ.w733528 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * w767398 Ω
      (w680086 (κ x).1) j
  have hc (γ : w618230 (Fin g)) : ∃ κ, w645446 γ κ := by
    choose b η hη h using fun x => γ.w084924 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω w976298 j => by rw [h x Ω w976298, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : w618230 (Fin g), γ.v223920 ∧ w645446 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, w243825, w243825,
      Fintype.card_fin, w310339]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : w618230 (Fin g), γ.v223920 ∧ w645446 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (w976298 : w021954 Ω) (x) : γ.w733528 Ω (p x) = he.choose.w733528 Ω (p x) :=
      funext fun j => (hκ x Ω w976298 j).trans (he.choose_spec.2 x Ω w976298 j).symm
    exact ⟨⟨κ, he⟩, fun Ω w976298 => w642606 (fun b => key Ω w976298 (.inl b)) fun b =>
      key Ω w976298 (.inr b)⟩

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
  · have hp : ‖∏ c, γ.w733528 Ω (w680086 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← w360971, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (w908846 _ _).trans w618193
    rw [v220501, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * w183200 g + 1) := by
          gcongr
          exact (w908846 _ _).trans w618193
      _ = _ := by rw [w561475, w183200]; ring
  · have hd : ‖(of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω
      (a + w680086 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω
          (a + w680086 (I i)) j) fun i j => by
          change ‖w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω
            (a + w680086 (I i)) j‖ ≤ B
          rw [norm_mul, w726714, one_mul]
          exact w908846 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans w618193
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω (a + w680086
        (I i)) j).det‖ ≤ T := by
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

theorem w769579.w512601 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (w976298 : Ω ∈ F) (γ : w618230 (Fin g)) :
      ∃ b : v892385 (Fin g) M, 1 / 2 ≤ ‖γ.w733528 Ω (w680086 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω w976298
  obtain ⟨b, hb⟩ :=
    γ.w762899 hM h₂ (w032708 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.w774935 hP
  refine ⟨b, ?_⟩
  rwa [w618230.w733528, norm_mul, γ.w814037, one_mul, hj Ω (h.w499241 Ω w976298), norm_mul, hη, one_mul,
    (hP g Ω (h.w499241 Ω w976298) _).1]

theorem w769579.w500027 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (w976298 : Ω ∈ F) : 1 ≤ 2 ^ w561475 g * ‖v220501 N M a χ (γ.w733528 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.w512601 hP hM h₂ hN w976298 γ
  have h₁ := norm_le_pi_norm (v220501 N M a χ (γ.w733528 Ω)) (.inl b)
  rw [v220501, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ w561475 g * (1 / 2) ^ w561475 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end w595962

end
