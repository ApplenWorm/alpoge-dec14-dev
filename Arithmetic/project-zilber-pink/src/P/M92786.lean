import P.M15767
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex Filter Topology w810138 w810138.w994896 w810138.w527224
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def v957874 (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem w049934 {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (v957874 w i j y b) = v957874 (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [v957874, apply_ite f]
theorem w358962 [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, v957874 w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [v957874, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem v629579 {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem w385465 {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem w460442 {f b Q w413276 : ℂ → ℂ} {κ w565278 : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (w085608 : f 0 ≠ 0) (w277002 : b 0 ≠ 0)
    (w269957 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (w413276 s) s) (h2 : HasDerivAt w413276 w565278 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (w565278 * Q 0 - w413276 0 * w413276 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf w085608).fun_sub ((L hf w085608).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb w277002).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, w085608, w277002, w269957])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne w085608, hb.continuous.continuousAt.eventually_ne w277002,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using w085608)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev w150603 (M : ℕ) (τ : w300491 g) (c : w529675 g M) : (Fin g → ℂ) → ℂ := w204303 M τ (w175595 c)
def w926911 (M : ℕ) (τ : w300491 g) (c₁ : w529675 g M) (z v : Fin g → ℂ) (c : w529675 g M) : ℂ :=
  deriv (fun s : ℂ => w150603 M τ c (z + s • v) / w150603 M τ c₁ (z + s • v)) 0
def w888800 (M : ℕ) (τ : w300491 g) (c₀ : w529675 g M) (p q : w529675 g M → ℂ) : Option (Fin 4 × w529675 g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![v455516 M c₀ τ, fun c => (v455516 M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : w300491 g} (h : τ ∈ w499241 g) {c₁ : w529675 g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem w764824 {s : ℂ} (h0 : w150603 M τ c₁ (z + s • v) ≠ 0) (e : w529675 g M) :
    HasDerivAt (fun s : ℂ => w150603 M τ e (z + s • v) / w150603 M τ c₁ (z + s • v)) (w926911 M τ c₁ (z + s • v) v e) s := by
  refine ((w735516 h _ z v s).fun_div (w735516 h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [w926911, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => w150603 M τ e (z + s • v) / w150603 M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem w963939 (h0 : w150603 M τ c₁ z ≠ 0) (e : w529675 g M) :
    HasDerivAt (fun s : ℂ => w150603 M τ e (z + s • v) / w150603 M τ c₁ (z + s • v)) (w926911 M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using w764824 h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem w584159 (h0 : w150603 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), w150603 M τ c₁ (z + s • v) ≠ 0 :=
  (w735516 h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem w636031 (h2 : 2 ∣ M) (h : 0 < M) (a b c d : w529675 g M) (e : ∀ i, 2 ∣ (w175595 a + w175595 b + w175595 d) i + w175595 c i) :
    ∃ (n : (w613553 g → Fin 2) → ℕ) (p : (w613553 g → Fin 2) → Fin 4 → w529675 g M), ∀ τ ∈ w499241 g, ∀ z w,
      2 ^ g * (w150603 M τ a (z + w) * w150603 M τ b (z - w) * w814753 M τ c * w814753 M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (w150603 M τ (p η 0) z * w150603 M τ (p η 1) z * w150603 M τ (p η 2) w * w150603 M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := w489787 h2 h (a := w175595 a) (b := w175595 b) (c := w175595 c) (d := w175595 d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [w769913, w769913, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem w502888 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : w529675 g M) (e : ∀ i, 2 ∣ (w175595 a + w175595 b + w175595 d) i + w175595 c i) :
    ∃ (n : (w613553 g → Fin 2) → ℕ) (p : (w613553 g → Fin 2) → Fin 4 → w529675 g M), ∀ τ ∈ w499241 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (w150603 M τ (p η 0) z / A * (w150603 M τ (p η 1) z / A)) *
        (w150603 M τ (p η 2) w / B * (w150603 M τ (p η 3) w / B)) =
      2 ^ g * (w150603 M τ a (z + w) * w150603 M τ b (z - w) * w814753 M τ c * w814753 M τ d) / (A ^ 2 * B ^ 2) :=
  (w636031 (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem v477196 (a b : w529675 g M) (i : w613553 g) : 2 ∣ (w175595 a + w175595 a + w175595 b) i + w175595 b i := by simp only [Pi.add_apply]; omega

theorem w561243 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (w529675 g M)) (c₀ c₁ : w529675 g M) :
    ∃ 𝒟 : w529675 g M → w529675 g M → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ, ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, w150603 M τ c₁ z ≠ 0 → ∀ c, w926911 M τ c₁ z v c =
        ∑ b, aeval (w888800 M τ c₀ y fun e => w150603 M τ e z / w150603 M τ c₁ z) (𝒟 c b) * w926911 M τ c₀ 0 v b := by
  by_cases! w512847 : ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (w512847 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := w512847
  choose q w087246 w105579 using fun c => v500975 h4 h h₀ (w175595 c + w175595 c₁ + w175595 c₀)
  choose n p H using fun c => w502888 h4 h c c₁ (q c) c₀ (w105579 c)
  obtain ⟨n', p', H'⟩ := w502888 h4 h c₁ c₁ c₀ c₀ (v477196 _ _)
  let L : _ → _ → w529675 g M → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun (n : (w613553 g → Fin 2) → ℕ) (p : _ → Fin 4 → w529675 g M) =>
    v957874 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun τ hτ e z0 z v y w617143 c => ?_⟩
  rw [← e] at z0
  replace z0 : w814753 M τ c₀ ≠ 0 := z0
  have w020316 : w814753 M τ (q c) ≠ 0 := fun x => w087246 c (e.le x)
  have w209388 := (w769913 τ c₀).trans_ne z0
  have := v629579 (κ := v455516 M c₀ τ (q c)) (κ' := 1) (w963939 hτ v w617143 c) (w358962 _ (p c · 2) (p c · 3) (w963939 hτ v w209388))
    (w358962 _ (p' · 2) (p' · 3) (w963939 hτ v w209388)) (by
      filter_upwards [w584159 hτ v w617143, w584159 hτ v w209388] with s a b
      rw [H c τ hτ z _ (w150603 M τ c₁ z), H' τ hτ z _ (w150603 M τ c₁ z), zero_add, v455516]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, w769913] at this
  simp only [L, map_mul, map_sub, w049934, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((v455516 M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show v455516 M c₀ τ (q c) ≠ 0 from div_ne_zero w020316 z0)]
  erw [add_sub_cancel_right]
  field_simp

theorem w905714 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (w529675 g M)) (c₀ c₁ : w529675 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ, ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, w150603 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => w150603 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => w150603 M τ c₀ (0 + s • v)) 0 =
        aeval (w888800 M τ c₀ (w926911 M τ c₀ 0 v) fun e => w150603 M τ e z / w150603 M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := w561243 h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := w502888 h4 h c₁ c₁ c₀ c₀ (v477196 _ _)
  let D : Option (Fin 4 × w529675 g M) → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × w529675 g M) → Option (Fin 4 × w529675 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    fun τ hτ e z0 z v w617143 => ?_⟩
  have w020316 : w814753 M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have w209388 := (w769913 τ c₀).trans_ne w020316
  let ξ : ℂ → _ := fun s => w888800 M τ c₀ (w926911 M τ c₀ 0 v) fun e => w150603 M τ e (0 + s • v) / w150603 M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (w150603 M τ (p η 0) z / w150603 M τ c₁ z * (w150603 M τ (p η 1) z / w150603 M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (w584159 hτ v w209388).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (w385465 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (w764824 hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (w926911 M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * w814753 M τ c₀ ^ 2 / w150603 M τ c₁ z ^ 2 * (w150603 M τ c₁ (z + s • v) * w150603 M τ c₁ (z + -s • v)) /
      w150603 M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (w150603 M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := w460442 (w735516 hτ _ z v) (w735516 hτ _ 0 v) (w584159 hτ v w617143).self_of_nhds (w584159 hτ v w209388).self_of_nhds
    (by simp [w617143, w020316]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, w769913]; field_simp
  have r : ∀ G, aeval (w888800 M τ c₀ (w926911 M τ c₀ 0 v) fun e => w150603 M τ e z / w150603 M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, w769913]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp

end w228282.w954241
