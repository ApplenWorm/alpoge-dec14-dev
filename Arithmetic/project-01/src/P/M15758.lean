import P.M45004

namespace w595962

open w242173.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : w529675 (Fin g) 2 → w529675 (Fin g) M} {γ : w618230 (Fin g)}

theorem w798248 (b : w529675 (Fin g) N) : v154270 N (v749107 b) (0 : V (Fin g)) := by
  simpa using w642523 (0 : V (Fin g)) b

theorem w618230.w004642 (γ : w618230 (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.w733528 Ω a j‖ = ‖w324956 Ω (γ.map a) j‖ := by
  rw [w618230.w733528, norm_mul, γ.w814037, one_mul]

theorem w750760 (I : Option (Fin g) → w529675 (Fin g) N) (b : w529675 (Fin g) M) :
    ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖v615937 Ω fun i => γ.map (a + v749107 (I i))‖) ^ w183200 g * ‖γ.w733528 Ω (v749107 b) none‖ := by
  have e : (of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 Ω (a + v749107 (I i)) j) =
      of fun i j => (ex (sym (v749107 (I i)) a) * γ.phase (a + v749107 (I i))) * w324956 Ω (γ.map (a + v749107 (I i))) j := by
    ext i j
    simp only [of_apply, w618230.w733528, mul_assoc]
  have p : ‖∏ i, ex (sym (v749107 (I i)) a) * γ.phase (a + v749107 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, w845024, γ.w814037, one_mul]
  simp only [v220501]
  rw [e, w304798, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem w618230.w446578 (hP : w824741) (γ : w618230 (Fin g)) (hN : N ≠ 0) (w976298 : w421579 Ω) (a : V (Fin g))
    (I : Option (Fin g) → w529675 (Fin g) N) : ∃ J : Option (Fin g) → w529675 (Fin g) N,
      ‖v615937 Ω fun i => γ.map (a + v749107 (J i))‖ = ‖v615937 Ω fun i => γ.map a + v749107 (I i)‖ := by
  choose J w513829 using fun i => γ.w828406 a hN (I i)
  exact ⟨J, w325140 hP w976298 w513829⟩

theorem w878443 {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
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

theorem w769579.w982064 (hP : w824741) (hA : w038650) (hC : w775907) (h : w769579 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (w976298 : w421579 Ω) : v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.w804374 hP hA hN₀ w976298 (γ.map a)
  obtain ⟨J, w513829⟩ := γ.w446578 hP hN₀ w976298 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω w976298 0
  obtain ⟨b, hb⟩ := γ.w936063 hM h₂ (hq.v873494 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.w083027 hP
  intro e
  have e' : ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [w750760, w513829, γ.w004642, hj Ω w976298, norm_mul, hη, one_mul, (hP g Ω w976298 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem w769579.w512830 (hP : w824741) (hB : w449432) (h : w769579 N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : w134742 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr‖ ≤ ‖v220501 N M a χ (γ.w733528 Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with w332491
  set A : ℝ := δ * ((M ^ g * c) ^ w183200 g * (1 / 2)) with w948971
  set K : ℝ := (C * B ^ (Fintype.card (w529675 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * w183200 g + 1) with w423438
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
    rw [γ.w004642]
    exact hB g R Ω hR w588651 _ _
  have low : A * Real.exp (-(w183200 g * s) * T) ≤ δ * ‖v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr‖ := by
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
    have small : ‖γ.w733528 Ω (v749107 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.w004642, (hP g Ω hS _).1]
      exact hT _ hc₀
    have w433116 : ∏ c ∈ Finset.univ.erase c₀, ‖γ.w733528 Ω (v749107 (χ c)) none‖ ≤ B ^ (Fintype.card (w529675 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => w908846 _
    have all : ‖∏ c, γ.w733528 Ω (v749107 (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (w529675 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small w433116 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (w529675 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * w183200 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, w423438]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [v220501]
    rw [norm_mul, norm_pow, norm_pow]
    have := w908846 (v749107 b)
    gcongr
  have key : A * Real.exp ((4 * t - w183200 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - w183200 g * s) * T = -(w183200 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ w921895]
  have := Real.add_one_le_exp ((4 * t - w183200 g * s) * T)
  nlinarith

theorem w769579.w752385 (hP : w824741) (h : w769579 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (w976298 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (w512847 : Z.IsSymm)
    (w305471 : ∀ᶠ t : ℂ in nhds 0, w421579 (Ω + t • Z))
    (diff : ∀ b : w529675 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => w385834 (Ω + t • Z) (v749107 b)) 0)
    (ne : v220501 N M a χ (γ.w733528 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => v220501 N M a χ (γ.w733528 (Ω + t • Z)) (.inr (.inr l)))
      (c * v220501 N M a χ (γ.w733528 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, w713276⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.w733528 (Ω + t • Z) (v749107 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.w084924 hP hM h₂ (w798248 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [w305471] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := w878443 (c := c) (b₀ := b₀)
    (f := fun (b : w529675 (Fin g) M) (t : ℂ) => γ.w733528 (Ω + t • Z) (v749107 b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 (Ω + t • Z) (a + v749107 (I i)) j).det) ^
      w183200 g)
    (fun b => by simpa only [v220501, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [v220501, zero_smul, add_zero, Function.comp, Pi.zero_apply] using w713276)
  refine h.w808836 Ω w976298 c' Z w512847 fun b => ?_
  obtain ⟨b', hb'⟩ := γ.w936063 hM h₂ ((w798248 b).v873494 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.w083027 hP
  have hu : γ.phase (v749107 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.w814037, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', w421579 Ω' → w385834 Ω' (v749107 b) = (γ.phase (v749107 b') * η)⁻¹ * γ.w733528 Ω' (v749107 b') none := fun Ω' h' => by
    rw [w618230.w733528, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (v749107 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => w385834 (Ω + t • Z) (v749107 b)) (by
      filter_upwards [w305471] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.w499241 Ω w976298), zero_smul, add_zero]
  ring

end w595962
