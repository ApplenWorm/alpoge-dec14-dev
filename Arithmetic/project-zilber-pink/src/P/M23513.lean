import Mathlib
import P.M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem w117227.mono {v : w541248 g} (w573381 : v ∈ w624951 g) {X X' : ℝ} (h : w117227 v X) (hX : X ≤ X') : w117227 v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using w573381.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def w107188 (g : ℕ) : Subalgebra ℂ (w541248 g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ w624951 g, ∀ X : ℝ, 1 ≤ X → w117227 v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v w573381 X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v w573381 X hX hs) (h' v w573381 X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v w573381 X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v w573381 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v w573381 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem w666512.w107188 {F : w541248 g → ℂ} (h : w666512 F) : F ∈ w107188 g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v w573381 X hX hs =>
    (h v w573381 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem w823072 (γ : w467740 g) : (fun v : w541248 g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ w107188 g := by
  have hs : w087111 (w107188 g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [w740389] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := w087111.det (𝓜 := w107188 g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (w107188 g).add_mem (((w087111.const _).mul hs) i j) (w874083 _)
  exact ⟨C, n, hC, fun v w573381 X hX hs => by simpa using h v w573381 X hX hs⟩

theorem w174995 (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem w222390 {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : w300491 g} (h : v354052 c τ) : v354052 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem w293450 (w367541 : w153466) (w345179 : w490032) (w128674 : w264635) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : w541248 g → ℂ} (hF : w666512 F)
    (γ : w467740 g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ w624951 g, v354052 c (sym (w177209 γ v)) →
      ‖w344779 M T (sym v) * F v‖ ≤ C * ‖w814753 M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (w128674 g).2 c hc
  obtain ⟨w171972, h2⟩ := (w128674 g).1 γ⁻¹
  obtain ⟨w534748, n, w234689, h3⟩ := (w107188 g).mul_mem ((w107188 g).pow_mem ((w107188 g).add_mem (w107188 g).one_mem (w823072 γ)) k)
    hF.w107188
  obtain ⟨w790561, δ, hδ, h4⟩ := hB.decay
  obtain ⟨w998768, h5⟩ := w174995 (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|w790561| * (w534748 * ((|w171972| + 1) * (|C1| + 1) ^ 6) ^ n) * |w998768| / δ ^ (k + 4 ^ g), by positivity, fun v w573381 hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (w367541 g).2.2.2 γ v w573381
  obtain ⟨s, hs1, w344415⟩ := hs _ w573381
  rw [← ((w345179 g v).2 γ hd).2.1] at w344415
  set t := w893002 (sym (w177209 γ v)) with ht
  have w846707 : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have w617143 : w117227 (w177209 γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [w016746] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have w020316 := h2 _ hv' _ hX w617143
  rw [← hact, inv_mul_cancel, (w367541 g).2.2.1 v w573381] at w020316
  have w209388 := h3 v w573381 ((|w171972| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (w020316.mono w573381 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self w171972]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have w874173 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have w574720 : ‖s‖ ^ k * ‖F v‖ ≤ w534748 * ((|w171972| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (w209388.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|w171972| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← w874173, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have w251368 : δ ≤ ‖s‖ * ‖w814753 M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [w344415, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have w640571 : ‖s‖ ^ 4 ^ g * ‖w344779 M T (sym v)‖ ≤ |w790561| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, w344415, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [w344779, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖w344779 M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖w344779 M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖w814753 M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖w344779 M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖w814753 M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|w790561| * Real.exp (-(δ * t))) * (w534748 * ((|w171972| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖w814753 M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |w790561| * (w534748 * ((|w171972| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖w814753 M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t w846707).trans (le_abs_self _)

theorem w768442 : w765132 := by
  intro a2 w367541 w345179 w128674 g M 𝒯 hL T hT k F hF w451795
  obtain ⟨hstab, -, hfin, w713276, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, w418967, -, hB⟩ := hL
  have w865262 : ∀ τ ∈ w499241 g, w074208 τ ∈ w624951 g := fun τ h => by
    show sym _ ∈ w499241 g
    rwa [(w367541 g).1 τ h]
  have hinv : ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, ∀ s : ℂ, w814753 M τ' = s • w814753 M τ →
      w344779 M T τ' * F (w074208 τ') = s ^ (k + 4 ^ g) * (w344779 M T τ * F (w074208 τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : w344779 M T τ' = s ^ 4 ^ g * w344779 M T τ := by
      simp only [w344779, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : w344779 M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => w713276 τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : w177209 γ (w074208 τ) = w074208 (v089970 γ.1 τ) := by rw [w177209, (w367541 g).1 τ hτ]
    have h3 := w451795 γ hγ _ (w865262 τ hτ) s (by rwa [h2, (w367541 g).1 _ hτ', (w367541 g).1 τ hτ]) (by rwa [(w367541 g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have w613870 : ∀ T' : Finset (w529675 g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => w344779 M T' (of τ))
      {τ | of τ ∈ w499241 g} := fun T' => by
    classical
    unfold w344779
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.w499379 a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (w613870 T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => w074208 (of τ)) τ
      (hF.1 _ (w865262 _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C w819175 hC using w293450 w367541 w345179 w128674 hM hc' hB hT k hF
  have : Fintype (w467740 g ⧸ w006465 g M) := Fintype.ofFinite _
  refine ⟨∑ q : w467740 g ⧸ w006465 g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := w418967 τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
  have w573381 := w865262 τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (w367541 g).2.2.2 h.1⁻¹ _ w573381
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((w345179 g _).2 γ ((w367541 g).2.2.2 γ _ w573381).1).2.1, (w367541 g).1 τ hτ]
    exact w222390 hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((w006465 g M).inv_mem h.2) τ hτ
  have h2 : sym (w177209 h.1⁻¹ (w074208 τ)) = v089970 (h.1⁻¹).1 τ := by rw [((w345179 g _).2 _ hd).2.1, (w367541 g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [w016746] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : w467740 g ⧸ w006465 g M => C q.out) (fun q _ => w819175 _) (Finset.mem_univ _))
    (by positivity))

end w810138.w468798
