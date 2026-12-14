import Mathlib
import P.M21610
import P.M63649

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem w310208 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem w644810 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem w013142 {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem w906773 {κ : Type} (x : κ → ℂ) : w478944 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem w864450 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem w545080 : v886128 (1 : v460876 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem w893910 (hL : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem w963817 (hL : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, w231131]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem v834731 (hL : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(hL g).1, show (1 : w467740 g).1 = 1 from rfl, w545080]
  exact ((hL g).2.2.1 τ).1

private theorem w009097 (hL : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 (v089970 γ⁻¹.1 τ) = τ := by
  rw [← w963817 hL _ _ hτ, mul_inv_cancel, v834731 hL]

private theorem w674475 (hL : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ⁻¹.1 (v089970 γ.1 τ) = τ := by
  rw [← w963817 hL _ _ hτ, inv_mul_cancel, v834731 hL]

private theorem w442319 (hL : v972529) {M : ℕ} (γ : w467740 g) :
    γ ∈ w006465 g M ↔ ∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [v834731 hL]; exact w906773 _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [w963817 hL _ _ hτ]
    exact w864450 (hy τ hτ) (hx _ (w893910 hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (w893910 hL x⁻¹ hτ)
    rw [w009097 hL x hτ] at h
    exact w203803 h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

private theorem w411104 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : v972529) (γ : w467740 g) :
    ∃ (π : w529675 g M ≃ w529675 g M) (ζ : w529675 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, w814753 M (v089970 γ.1 τ) (π i) = s * ζ i * w814753 M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem w626171 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : v972529) (γ : w467740 g) {τ₁ τ₂ : w300491 g}
    (h₁ : τ₁ ∈ w499241 g) (h₂ : τ₂ ∈ w499241 g) (h : w478944 (w814753 M τ₁) (w814753 M τ₂)) :
    w478944 (w814753 M (v089970 γ.1 τ₁)) (w814753 M (v089970 γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := w411104 hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem w451048 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : v972529) (γ : w467740 g)
    {f : w300491 g → ℂ} (hf : f ∈ w500648 (g := g) M) :
    ∃ f' ∈ w500648 (g := g) M, ∀ τ ∈ w499241 g, (f' τ = 0 ↔ f (v089970 γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := w411104 hM hB hL γ
  let q : w529675 g M → MvPolynomial (w529675 g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (w814753 M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : w814753 M (v089970 γ.1 τ) = s • fun j => ζ (π.symm j) * w814753 M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have w000881 : eval (w814753 M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * w814753 M τ (π.symm j)) P := by
    change aeval (w814753 M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * w814753 M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (w814753 M τ) (bind₁ q P) = 0 ↔ eval (w814753 M (v089970 γ.1 τ)) P = 0
  rw [hact, w310208 hP, w000881, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem w362057 (hB : Base g M c 𝒯) (P : MvPolynomial (w529675 g M) ℂ) :
    w131941 fun τ => eval (w814753 M τ) P := by
  unfold w131941
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.w499379 i)

end Base

theorem w146316 : v011509 := by
  intro g M 𝒯 w086161
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := w086161
  have hL := w465531
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (w006465 g M).Normal := ⟨fun n hn γ => by
    rw [w442319 hL] at hn ⊢
    intro τ hτ
    have h₁ := w893910 hL γ⁻¹ hτ
    have h := w626171 hM hB hL γ h₁ (w893910 hL n h₁) (hn _ h₁)
    rwa [w009097 hL γ hτ, ← w963817 hL _ _ h₁, ← w963817 hL _ _ hτ] at h⟩
  refine ⟨w442319 hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : w467740 g, ∃ p : (w529675 g M ≃ w529675 g M) × (w529675 g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w814753 M (v089970 γ.1 τ) (p.1 i) = s * p.2 i * w814753 M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := w411104 hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := w529675 g M ≃ w529675 g M)).prod
        (Set.Finite.pi (t := fun _ : w529675 g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have w789555 : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ w006465 g M := by
      intro γ δ e
      rw [w442319 hL]
      intro τ hτ
      have h₁ := w893910 hL γ⁻¹ hτ
      obtain ⟨s, hs, w410163⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, w368920⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, w814753 M τ ((Φ δ).1 i) = s * (Φ δ).2 i * w814753 M (v089970 γ⁻¹.1 τ) i := by
        intro i
        have h := w410163 i
        rwa [e, w009097 hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, w404670⟩ := hB.w344779 _ (w893910 hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact w404670 (Finset.prod_eq_zero hi (by rw [w368920, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [w963817 hL _ _ hτ, w368920, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (w467740 g ⧸ w006465 g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : w467740 g ⧸ w006465 g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : w467740 g ⧸ w006465 g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (w789555 _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, w404670⟩ := hB.w344779 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact w404670 (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ w500648 M ∧ ∃ f ∈ T, ∀ τ ∈ w499241 g, (f' τ = 0 ↔ f (v089970 γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨w893910 hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (w893910 hL γ hσ)).2 ?_⟩
      rw [w674475 hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨v089970 γ⁻¹.1 τ, ⟨w893910 hL _ hτ, fun f hf => ?_⟩, w009097 hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := w451048 hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨w893910 hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (w442319 hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (w814753 M (v089970 γ.1 τ')) P = 0
      have w918091 : eval (w814753 M τ') P = 0 := h0
      rw [e, w310208 hP, w918091, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (v834731 hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := w411104 hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖w814753 M (v089970 γ.1 τ)‖ = ‖s‖ * ‖w814753 M τ‖ := by
      rw [← norm_smul]
      refine w013142 π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨w362057 hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (w814753 M τ') P = s ^ k * eval (w814753 M τ) P
      rw [e, w310208 hP]
    · exact w644810 hP _

end w810138
