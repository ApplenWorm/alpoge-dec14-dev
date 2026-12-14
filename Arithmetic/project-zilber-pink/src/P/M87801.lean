import P.M64158

set_option autoImplicit false

noncomputable section
namespace v805736.w190024
open Matrix Complex
open w810138 hiding w232148 w382262
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (w529675 g M))} {f : w300491 g → ℂ}

structure w947202 : Prop where
  l1 : v804937
  w079641 : v972529
  w811016 : w753698
  w886459 : w005260
  w550863 : w526792
  a2 : v011509
  st : w468293
  w665339 : w194522
  ac : w550012

theorem w963817 (w079641 : v972529) (γ δ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  obtain ⟨a1, a2, -, w560602⟩ := w079641 g
  rw [a1, a1, a1, ← ((w560602 _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem w303234 (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ⁻¹.1 (v089970 γ.1 τ) = τ := by
  rw [← w963817 w079641 _ _ h, inv_mul_cancel, (w079641 g).1]
  refine Eq.trans ?_ ((w079641 g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w378406 (ac : w550012) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g ∧
    w040329 (v089970 γ.1 τ) = w041377 γ * w040329 τ * (w041377 γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((v089970 γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, w560602⟩ := ac g
  obtain ⟨w747348, w583709, w462446, -⟩ := (w560602 _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at w747348 w583709 w462446
  rw [(a1 γ τ).2] at w462446
  exact ⟨w747348, w583709, w462446⟩

theorem w307144 {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem w697568 {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem w296050 (w886459 : w005260) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : w300491 g, v354052 c ρ → 0 ≤ w893002 ρ ∧
    (∀ p q, |w040329 ρ p q| ≤ B * (1 + w893002 ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + w893002 ρ) ^ g := by
  obtain ⟨c', h', h⟩ := w886459 g c hc
  have w674330 := inv_pos.2 hc
  have w399631 := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have w253539 : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ w893002 ρ := Finset.sum_nonneg fun i _ => w253539 i
  have w747348 : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + w893002 ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ w893002 ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => w253539 i) (Finset.mem_univ p)]
  have w583709 : ∀ p q, |(w040329 ρ + v509967 (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have w462446 : |v509967 (ρ.map im) p q| ≤ c⁻¹ * (1 + w893002 ρ) := by
      have : 0 ≤ c⁻¹ * (1 + w893002 ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [v509967, w747348, this]
    have w810668 := abs_sub ((w040329 ρ + v509967 (ρ.map im)) p q) (v509967 (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at w810668
    nlinarith [w583709 p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [w040329, v509967] using w583709 (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) w747348
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem w467719 (d : w194980 𝔥 a j w) (γ : G) {τ : w300491 g} (t : τ ∈ v232593 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.w317477 γ τ t, norm_mul, norm_pow]
  ring

theorem w790485 (H : w947202) (S : v568754 𝔥 a j w G₀ M 𝒯) (hf : w232148 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ v232593 𝔥, ∀ γ : w467740 g, v354052 c (v089970 γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + w893002 (v089970 γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, w223984, y2⟩ := S.w996675.ne
  obtain ⟨n1, w570428, -⟩ := (H.w811016 g τ₀).2.1 𝔥 ⟨t₀, S.w996675.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ w223984⟩
  have fin := H.w665339 g c 𝔥 τ₀ hc n1
  rw [← w570428] at fin
  haveI := (H.a2 g M 𝒯 S.w441847).2.2.1
  obtain ⟨C, n, hC⟩ := hf.w609506
  obtain ⟨B, w858269, hB⟩ := w296050 (g := g) H.w886459 hc
  choose K K0 hK using fun γ : w467740 g => w307144 (w041377 γ⁻¹) (w041377 γ⁻¹)⁻¹
  let φ : w467740 g → Set (w300491 g) × (w467740 g ⧸ w006465 g M) := fun γ => (v089970 γ.1 '' v232593 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : v089970 γ.1 τ ∈ v089970 β.1 '' v232593 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have w694113 : v089970 β⁻¹.1 (v089970 γ.1 τ) = σ := by rw [← e, w303234 H.w079641 β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [w963817 H.w079641 _ _ t.1, w694113])
  have w033666 : a γ' τ = σ := by rw [(x τ t).1, w963817 H.w079641 _ _ t.1, w694113]
  obtain ⟨t0, w747348, -⟩ := hB _ r
  have w583709 := hK β _ _ w747348
  rw [← (w378406 H.ac β⁻¹ r.1).2.1, w694113] at w583709
  have w277002 : 0 ≤ ((w040329 σ)ᵀ * w040329 σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (w040329 σ q p)
  rw [← w467719 S.w996675 γ' t, ← hf.inv γ' m τ t, w033666, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + w893002 (v089970 γ.1 τ))))]

theorem v818318 (H : w947202) (S : v568754 𝔥 a j w G₀ M 𝒯) (hf : w232148 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ v232593 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖w814753 M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖w344779 M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖w814753 M τ‖ ^ 4 ^ g) ∧
      ‖w814753 M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.w441847
  obtain ⟨C, n, C0, hC⟩ := w790485 H S hf hc
  obtain ⟨B, w858269, hB⟩ := w296050 (g := g) H.w886459 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have w042049 : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.w550863 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, w747348, w583709⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have w761428 : 0 < ((v089970 γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖w814753 M τ‖ ^ 4 * (τ.map im).det = ‖w814753 M (v089970 γ.1 τ)‖ ^ 4 * ((v089970 γ.1 τ).map im).det := by
    rw [← (w378406 H.ac γ t.1).2.2, pow_mul ‖w814753 M (v089970 γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.w441847).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖w814753 M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) w747348)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, w097175⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := w097175 τ t.1
    have w617143 : ∀ i, ‖w814753 M (v089970 γ.1 τ) (π i)‖ = ‖s‖ * ‖w814753 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have w020316 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, w617143, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at w020316
    have w209388 : δ ≤ ‖s‖ * ‖w814753 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (w617143 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [w344779, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le w209388 _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (w020316.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) w583709 w761428.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem w338197 (l : w816164 g M 𝒯) {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (w529675 g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem w379307 (H : w947202) : w190024 := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.w441847
  obtain ⟨-, -, -, nz, -, -, -, w975834⟩ := H.a2 g M 𝒯 S.w441847
  have ch : w429824 M (4 ^ g) (w344779 M T) := by
    convert w975834 _ _ (w338197 S.w441847 hT) using 1
    funext τ
    simp [w344779]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.w499379.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.w441847
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have w694113 : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, w694113]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := v818318 H S hf
    obtain ⟨K, hK⟩ := w697568 δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end v805736.w190024
