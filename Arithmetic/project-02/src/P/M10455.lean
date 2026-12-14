import P.M80041
import P.M89735

section

open w403962.w732699
namespace w595962

open Matrix

open NumberField Height Module w277889

variable {g N M : ℕ}

theorem w343493 (hP : w824741) (hC : w775907) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      w021954 Ω → w134742 χ → α ≠ 0 →
        v220501 N M (v422919 M l) χ (w767398 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      v220501 N M (v422919 M l) χ (w767398 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    w355689 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, w269957, hy⟩ := z.w799957
  obtain ⟨χ, m, n⟩ := w501563 hP hC hM h₄ z.w499241
  have w456816 (b) : w498431 z.Ω (w680086 b) = κ * z.i (z.y b) := congrFun hy b
  have w636601 (b) : w767398 z.Ω (w680086 b) none = κ * z.i (z.y b) :=
    (hP g _ z.w499241 _).1.trans (w456816 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [w456816, o, map_zero, mul_zero])
  have w109557 : w183200 g ≠ 0 := by
    unfold w183200
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * w183200 g + 1)) (fun x =>
    (w ^ w183200 g) x.1 * z.y x.2)
    ((∏ c, w498431 z.Ω (w680086 (χ c))) ^ 4 * κ ^ ((g + 2) * w183200 g + 1))
      ((M ^ g * μ) ^ w183200 g * κ) z.w499241 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ w269957))
    (funext fun b => by simp [v220501, w636601, w456816, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * v466447 N z.Ω (v422919 M l) I) ^ w183200 g * w767398 z.Ω
        (w680086 b) none = _
      simp only [hw, w636601, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have w253539 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ w183200 g) x.1 * z.y x.2) ≤ w183200 g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ w183200 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using w253539
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ w183200 g := Nat.one_le_cast.2 w109557.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem w549644 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => w211005 (g x) (M x) (R x) := by
  unfold w211005 w310339 w982784 w345416 w561475 w183200
  fun_prop

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

open w277889

variable {g N M : ℕ} {a : w340506 (Fin g)} {χ : v892385 (Fin g) 2 →
    v892385 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w199795 (hP : w824741) (hE : w735769) (hM : M ≠ 0) (h₂ : Even M)
    (ha : v154270 M a 0) (j : Option (Fin g)) :
      w787938 {ξ | w021954 (v348260 M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.w733528 (v348260 M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.w084924 hP hM h₂ ha
  refine ((hE g M b j).v319878 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem w228457 (hM : M ≠ 0) {a' : w340506 (Fin g)} (ha : v154270 M a 0)
    (ha' : v154270 M a' 0) :
    IsOfFinOrder (w244397 (w040172 a' a)) := by
  obtain ⟨l, rfl⟩ := w109969.1 ha
  obtain ⟨l', rfl⟩ := w109969.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [w244397, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [w040172, v422919, w099752, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem w702268 (hP : w824741) (hE : w735769) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : v154270 M a 0) (i : w315044 g N M) :
      w787938 {ξ | w021954 (v348260 M ξ)} (w982784 g)
      fun ξ => v220501 N M a χ (γ.w733528 (v348260 M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : v892385 (Fin g) n), n ∣ M → v154270 M (w680086 b) 0 :=
    fun b hn => by
    simpa using (w726796 0 b).v873494 hM hn
  have h₀ : ∀ b : v892385 (Fin g) M,
    w787938 {ξ | w021954 (v348260 M ξ)} (2 * g + 2) fun ξ =>
    γ.w733528 (v348260 M ξ) (w680086 b) none :=
    fun b => by simpa using w199795 hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((w787938.v227210 fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      w982784, w561475, w183200, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := w787938.det (F := fun ξ => of fun i j =>
      w244397 (w040172 (w680086 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.w733528 (v348260 M ξ) (a + w680086 (I i)) j)) fun i
        j =>
        (w199795 hP hE hM h₂ (((w726796 a (I i)).v873494 hM hN).trans
          ha) j).v319878
          (w228457 hM ha (hp _ hN))
    refine (((hd.pow (w183200 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [v220501, mul_left_comm (w244397 _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528 (v348260 M ξ)
          (a + w680086 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', w982784, w561475, ← he]
      generalize w183200 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : w340506 (Fin g)}
  {χ : v892385 (Fin g) 2 → v892385 (Fin g) M} {γ : w618230 (Fin g)}

theorem w134292 (b : v892385 (Fin g) N) :
    v154270 N (w680086 b) (0 : w340506 (Fin g)) := by
  simpa using w726796 (0 : w340506 (Fin g)) b

theorem w618230.w299078 (γ : w618230 (Fin g)) (a : w340506 (Fin g))
    (j : Option (Fin g)) :
    ‖γ.w733528 Ω a j‖ = ‖w767398 Ω (γ.map a) j‖ := by
  rw [w618230.w733528, norm_mul, γ.w814037, one_mul]

theorem w750760 (I : Option (Fin g) → v892385 (Fin g) N) (b : v892385 (Fin g) M) :
    ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖v615937 Ω fun i => γ.map (a + w680086 (I i))‖) ^ w183200 g * ‖γ.w733528
        Ω (w680086 b) none‖ := by
  have e : (of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528 Ω
    (a + w680086 (I i)) j) =
      of fun i j =>
        (w244397 (w040172 (w680086 (I i)) a) * γ.phase (a + w680086
          (I i))) * w767398 Ω (γ.map (a + w680086 (I i))) j := by
    ext i j
    simp only [of_apply, w618230.w733528, mul_assoc]
  have p : ‖∏ i, w244397 (w040172 (w680086 (I i)) a) * γ.phase
    (a + w680086 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, w726714, γ.w814037, one_mul]
  simp only [v220501]
  rw [e, w299573, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem w618230.w446578 (hP : w824741) (γ : w618230 (Fin g)) (hN : N ≠ 0)
    (w976298 : w021954 Ω) (a : w340506 (Fin g))
    (I : Option (Fin g) → v892385 (Fin g) N) : ∃ J : Option (Fin g) → v892385 (Fin g) N,
      ‖v615937 Ω fun i => γ.map (a + w680086 (J i))‖ = ‖v615937 Ω fun i =>
        γ.map a + w680086 (I i)‖ := by
  choose J w513829 using fun i => γ.w033163 a hN (I i)
  exact ⟨J, w325140 hP w976298 w513829⟩

theorem w878443 {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem w769579.w982064 (hP : w824741) (hA : w038650) (hC : w775907)
    (h : w769579 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (w976298 : w021954 Ω) :
      v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.w804374 hP hA hN₀ w976298 (γ.map a)
  obtain ⟨J, w513829⟩ := γ.w446578 hP hN₀ w976298 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω w976298 0
  obtain ⟨b, hb⟩ := γ.w762899 hM h₂ (hq.v873494 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.w774935 hP
  intro e
  have e' : ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [w750760, w513829, γ.w299078, hj Ω w976298, norm_mul, hη, one_mul,
    (hP g Ω w976298 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem w769579.w512830 (hP : w824741) (hB : w449432) (h : w769579 N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : w134742 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr‖ ≤ ‖v220501 N M a χ (γ.w733528 Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with w332491
  set A : ℝ := δ * ((M ^ g * c) ^ w183200 g * (1 / 2)) with w948971
  set K : ℝ := (C * B ^ (Fintype.card (v892385 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * w183200 g +
    1) with w423438
  have w931902 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have w921895 : 0 < A := by positivity
  have hu : 0 < 4 * t - w183200 g * s := by
    simp only [w183200, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - w183200 g * s), fun Ω w976298 b hb => ?_⟩
  have hS := h.w499241 Ω w976298
  obtain ⟨hW, q, hq, hT⟩ := hd Ω w976298
  set T := Ω.trace.im
  have w588651 : w034953 (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.w258963 Ω w976298 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have w908846 : ∀ x, ‖γ.w733528 Ω x none‖ ≤ B := fun x => by
    rw [γ.w299078]
    exact hB g R Ω hR w588651 _ _
  have low : A * Real.exp (-(w183200 g * s) * T) ≤ δ * ‖v220501 N M a χ
    (γ.w733528 Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, w513829⟩ := γ.w446578 hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.w512601 hP hM h₂ hN w976298 γ
    have e : A * Real.exp (-(w183200 g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ w183200 g * (1 / 2)) := by
      rw [show -(w183200 g * s) * T = w183200 g * (-s * T) by ring, Real.exp_nat_mul, w948971]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inr (J, b₀)))‖
    rw [w750760, w513829]
    gcongr
  have up : ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : v154270 4 (γ.map.symm q) 0 := by
      rw [← γ.w819990, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.v873494 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.w819990, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.w733528 Ω (w680086 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.w299078, (hP g Ω hS _).1]
      exact hT _ hc₀
    have w433116 : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.w733528 Ω (w680086 (χ c)) none‖ ≤ B ^ (Fintype.card
      (v892385 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => w908846 _
    have all : ‖∏ c, γ.w733528 Ω (w680086 (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (v892385 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small w433116 (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (v892385 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * w183200 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, w423438]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [v220501]
    rw [norm_mul, norm_pow, norm_pow]
    have := w908846 (w680086 b)
    gcongr
  have key : A * Real.exp ((4 * t - w183200 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - w183200 g * s) * T = -(w183200 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ w921895]
  have := Real.add_one_le_exp ((4 * t - w183200 g * s) * T)
  nlinarith

theorem w769579.w752385 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (w976298 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (w512847 : Z.IsSymm)
    (w305471 : ∀ᶠ t : ℂ in nhds 0, w021954 (Ω + t • Z))
    (diff : ∀ b : v892385 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      w498431 (Ω + t • Z) (w680086 b)) 0)
    (ne : v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => v220501 N M a χ (γ.w733528 (Ω + t • Z)) (.inr (.inr l)))
      (c * v220501 N M a χ (γ.w733528 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, w713276⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.w733528 (Ω + t • Z) (w680086 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.w084924 hP hM h₂ (w134292 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [w305471] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := w878443 (c := c) (b₀ := b₀)
    (f := fun (b : v892385 (Fin g) M) (t : ℂ) =>
      γ.w733528 (Ω + t • Z) (w680086 b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => w244397 (w040172 (w680086 (I i)) a) * γ.w733528
        (Ω + t • Z) (a + w680086 (I i)) j).det) ^
      w183200 g)
    (fun b => by simpa only [v220501, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [v220501, zero_smul, add_zero, Function.comp, Pi.zero_apply] using w713276)
  refine h.w808836 Ω w976298 c' Z w512847 fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.w762899 hM h₂ ((w134292 b).v873494 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.w774935 hP
  have hu : γ.phase (w680086 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.w814037, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', w021954 Ω' →
    w498431 Ω' (w680086 b) = (γ.phase (w680086 b') * η)⁻¹ * γ.w733528 Ω'
    (w680086 b') none := fun Ω' h' => by
    rw [w618230.w733528, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (w680086 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => w498431 (Ω + t • Z) (w680086 b)) (by
      filter_upwards [w305471] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.w499241 Ω w976298), zero_smul, add_zero]
  ring

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

open w277889 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem w769579.w973394 (hP : w824741) (hA : w038650) (hC : w775907)
    (hB : w449432)
    (hE : w735769) (h : w769579 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    w355689 g N M (w023460 (w211005 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine w343493 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β w976298 hχ hα hu hw =>
    ?_
  have ha : v154270 M (v422919 M l) 0 := w109969.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := w014242 hP hM h₂ hN ha χ
  have red : ∀ Ω, w021954 Ω → ∃ s ξ, v348260 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      v220501 N M (v422919 M l) χ (w767398 Ω) = c • v220501 N M (v422919 M l) χ
        ((δ s).w733528 (v348260 M ξ)) := fun Ω w976298 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω w976298
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' w976298 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := w615091 hM (h.w499241 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.w499241 _ hF) ▸ h₃.w212198 hP w976298 (h.w499241 _ hF)⟩
  have back : ∀ s Ω', w021954 Ω' → ∃ Ω, w021954 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      v220501 N M (v422919 M l) χ ((δ s).w733528 Ω') = c • v220501 N M (v422919 M l) χ (w767398 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.w212198 (N := N) (a := v422919 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (w315044 g N M) S (w211005 g M R) :=
    { domain := {ξ | w021954 (v348260 M ξ)}
      reduced := {ξ | v348260 M ξ ∈ F}
      value := fun s ξ => v220501 N M (v422919 M l) χ ((δ s).w733528 (v348260 M ξ))
      pos := by unfold w211005; positivity
      w455934 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      w323271 := card.trans (by unfold w211005; omega)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => h.w499241 _ hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w148789 := fun s i => (w702268 hP hE hM h₂ hN ha i).mono (by
        unfold w211005; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.w212198 (N := N) (a := v422919 M l) (χ := χ) hP h₁ h₃
        obtain ⟨w005195, rfl⟩ := w615091 hM h₃.1
        exact ⟨w005195, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', w005195, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', w005195, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.w258963 _ hξ).shift hR (B := w211005 g M R) (by
          unfold w211005; omega) ht
        refine ⟨k.v458770 (by positivity), fun s => (w789281 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.w500027 (a := v422919 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (w345416 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ w561475 g * w345416 g M R ≤ w211005 g M R by
          unfold w211005; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ w211005 g M R := by unfold w211005; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω w976298
  refine w070694 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.w499241 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have w305471 : ∀ᶠ t : ℂ in 𝓝 0, w021954 (v348260 M (ξ + t • v)) :=
      line.continuousAt.eventually (w187598.mem_nhds (by simpa using h.w499241 _ hξ))
    refine w526190 hM (h.w752385 (a := v422919 M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (w587005 v)
      (by simpa only [w945310] using w305471) (fun b => ?_)
      (h.w982064 hP hA hC hM h₂ hN (h.w499241 _ hξ)) fun j => by
        simp only [← w945310]; exact hd j)
    have w464246 := (hE g M b none).choose_spec.1.v950055 w187598 _ w305471.self_of_nhds
    refine (w464246.differentiableAt.comp 0 line).congr_of_eventuallyEq (w305471.mono fun t ht => ?_)
    simp only [← w945310, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.w512830 (a := v422919 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, w118076 hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.w982064 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem w323628 : w265983 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := v579139
  refine ⟨N, fun g M => w023460 (w211005 g M (R g)), h₁, w993052.comp
    (w549644 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.w751606 w814561 w503005 h₃, fun M hM hN =>
    hF.w973394 w814561 w503005 w359012 w412323 w048753 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end w595962

end
