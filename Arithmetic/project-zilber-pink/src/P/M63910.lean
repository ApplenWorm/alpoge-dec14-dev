import P.M54659
import P.M78078
import P.M36754
import P.M35809
set_option autoImplicit false
noncomputable section
section
namespace w228282.w954241
open Matrix Complex Filter Topology w810138 w810138.w994896 w810138.w527224
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open w056784.H (w558988)
theorem w242710 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : w529675 g M) (e : ∀ i, 2 ∣ (w175595 a + w175595 b + w175595 d) i + w175595 c i) :
    ∃ (n : (w613553 g → Fin 2) → ℕ) (p : (w613553 g → Fin 2) → Fin 4 → w529675 g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ w499241 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (w150603 M τ (p η 0) z / A * (w150603 M τ (p η 1) z / A)) *
        (w150603 M τ (p η 2) w / B * (w150603 M τ (p η 3) w / B)) =
      2 ^ g * (w150603 M τ a (z + w) * w150603 M τ b (z - w) * w814753 M τ c * w814753 M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := w502888 h4 h a b c d e
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [w571579]; exact (congrArg ex (by push_cast; field_simp)).trans (w158689 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem w289034 {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : w558988 (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((w558988.v910903 a).pow n).mul ((w558988.v910903 b).mul (w558988.v910903 c))).mono (by omega)
theorem w694445 {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, w558988 a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : w558988 (a + 2 + Fintype.card H) (v957874 w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, w558988 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [w558988.v910903 _, w558988.v665726]
  w558988.v078602 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem w315340 (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (w529675 g M) ≤ N)
    (hH : Fintype.card (w613553 g → Fin 2) ≤ N) (Z : Set (w529675 g M)) (c₀ c₁ : w529675 g M) :
    ∃ 𝒟 : w529675 g M → w529675 g M → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ, (∀ a b, w558988 (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, w150603 M τ c₁ z ≠ 0 → ∀ c, w926911 M τ c₁ z v c =
        ∑ b, aeval (w888800 M τ c₀ y fun e => w150603 M τ e z / w150603 M τ c₁ z) (𝒟 c b) * w926911 M τ c₀ 0 v b := by
  by_cases! w512847 : ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => w558988.v665726, fun τ a b => (w512847 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := w512847
  choose q w087246 w105579 using fun c => v500975 h4 h h₀ (w175595 c + w175595 c₁ + w175595 c₀)
  choose n p w791763 H using fun c => w242710 h4 h c c₁ (q c) c₀ (w105579 c)
  obtain ⟨n', p', w987061, H'⟩ := w242710 h4 h c₁ c₁ c₀ c₀ (v477196 _ _)
  let L : _ → _ → w529675 g M → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun (n : (w613553 g → Fin 2) → ℕ) (p : _ → Fin 4 → w529675 g M) =>
    v957874 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((w558988.w755921 g).mul (((w558988.v910903 _).mul (w694445 (fun η => w289034 ((w791763 c η).trans hM) _ _ _) _ _ _ b)).v121055
      ((w558988.v910903 _).mul (w694445 (fun η => w289034 ((w987061 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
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
theorem w274013 (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (w529675 g M) ≤ N)
    (hH : Fintype.card (w613553 g → Fin 2) ≤ N) (Z : Set (w529675 g M)) (c₀ c₁ : w529675 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ, w558988 (80 * N) W ∧ ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, w150603 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => w150603 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => w150603 M τ c₀ (0 + s • v)) 0 =
        aeval (w888800 M τ c₀ (w926911 M τ c₀ 0 v) fun e => w150603 M τ e z / w150603 M τ c₁ z) W := by
  obtain ⟨𝒟, w044916, hD⟩ := w315340 h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, w791763, H⟩ := w242710 h4 h c₁ c₁ c₀ c₀ (v477196 _ _)
  let D : Option (Fin 4 × w529675 g M) → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × w529675 g M) → Option (Fin 4 × w529675 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × w529675 g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, w558988 (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact w558988.v665726
    fin_cases i
    iterate 3 exact w558988.v665726
    exact (w558988.v078602 fun b _ => (w044916 c b).mul (w558988.v910903 _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, w558988 (12 * N) (δ (F η)) := fun η => (((w558988.v910903 _).mul (w558988.v910903 _)).w107538 s1).mono (by omega)
  have w624511 : ∀ G, (∀ η, w558988 (35 * N) (G η)) → w558988 (38 * N) (S G) := fun G x =>
    (w558988.v078602 fun η _ => (w289034 ((w791763 η).trans hM) _ _ _).mul ((x η).w876644 ρ)).mono (by rw [Finset.card_univ]; omega)
  have w886459 := w624511 _ fun η => (s2 η).mono (by omega)
  have w407511 : w558988 2 (2 : MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ) := by simpa using w558988.int (n := 2) le_rfl
  have w215507 := w558988.w755921 (σ := Option (Fin 4 × w529675 g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at w215507
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (w215507.mul ((((w624511 _ fun η => ((s2 η).w107538 s1).mono (by omega)).mul (w407511.pow g)).mono (by omega)).v121055 (w886459.mul w886459))).mono
      (by omega),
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
end
section
namespace w228282.w954241
open Matrix Complex Filter Topology w810138 w810138.w994896 w810138.w527224
open Real (posLog)
variable {g M : ℕ}
theorem w757104 (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ w499241 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : w529675 g M) z
    (u x : w529675 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → w814753 M τ c₀ ≠ 0 → w150603 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = v455516 M c₀ τ c ∧ φ (x c) = w150603 M τ c z / w150603 M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (w529675 g M) (w529675 g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (w613553 g → Fin 2))) ∧
      ∀ w b, w926911 M τ c₀ 0 w b = ∑ c, φ (A b c) * w926911 M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 w617143 hx h1 hA w583709
  choose hu hx w279451 bu bi using hx
  replace w583709 : w732326 v E 1 2⁻¹ := w583709.trans (pow_one E).ge
  replace bu : ∀ e, w732326 v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, w732326 v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace w279451 : ∀ c, w732326 v E 0 (x c) := fun c => (w279451 c).trans (pow_zero E).ge
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have w007793 : ∀ n : ℕ, w732326 v E 0 (ζ ^ n) := fun n => by
    rw [w732326, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, w571579, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (w158689 1)), map_one]),
      one_pow, pow_zero]
  choose q w087246 w105579 using fun a b => v500975 h4 h hτ (w175595 a + w175595 b + w175595 c₀)
  choose n p H using fun a b => w502888 h4 h a b (q a b) c₀ (w105579 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (w150603 M τ c₁ t) (w150603 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : w529675 g M → k, ∀ a, φ (y a) = 2 ^ g * w150603 M τ a (z + z) * w814753 M τ c₀ ^ 3 / w150603 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := w087246 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, w769913, v455516]
        field_simp⟩
  obtain ⟨n', p', D⟩ := w489787 (.trans ⟨2, rfl⟩ h4) h (a := w175595 c₁) (b := w175595 c₁) (c := w175595 c₁) (d := -w175595 c₁) (s := w175595 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [w986420, add_neg_cancel, neg_zero, w769913, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero w617143 w617143) w617143) w617143)),
      map_sum, eq_comm, div_eq_iff (by simpa using w617143), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, v455516, inv_pow, pow_add]
    field_simp)
  have : Nonempty (w529675 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have w253539 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : w732326 v E (1 * (g + g) + 3 + Fintype.card (w613553 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact w732326.v078602 h1 hA (fun η => (((((w583709.pow _).mul (w007793 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : w529675 g M → w529675 g M → k := fun b =>
    v957874 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, w732326 v E (1 + Fintype.card (w613553 g → Fin 2)) (L b c) := fun b => w732326.v957874 h1 hA (fun η => (w007793 _).mul ((w279451 _).mul (w279451 _))) w279451 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    w732326.mono h1 (bi'.mul (w732326.add h1 hA (w732326.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).v480196))
      (by omega), fun w b => ?_⟩
  have w209388 := (w769913 τ c₀).trans_ne z0
  have := v629579 (κ := v455516 M c₀ τ (q a b)) (κ' := v455516 M c₀ τ (q a c₀)) (w963939 hτ w w209388 b)
    (w358962 _ (p a b · 0) (p a b · 1) (w963939 hτ w w617143)) (w358962 _ (p a c₀ · 0) (p a c₀ · 1) (w963939 hτ w w617143)) (by
      filter_upwards [w584159 hτ w w617143, w584159 hτ w w209388] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, v455516, v455516]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, w769913, v455516] at this
  have w223984 := (map_ne_zero φ).2 w253539
  have e : 2 ^ g * (w150603 M τ a (z + z) * w814753 M τ c₀ * w814753 M τ (q a c₀) * w814753 M τ c₀) / (w150603 M τ c₁ z ^ 2 * w150603 M τ c₁ z ^ 2) =
      φ (y a) * (w814753 M τ (q a c₀) / w814753 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, w049934, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, v455516]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (w087246 a c₀) z0)).2 this]
  have := w087246 a b
  have := w087246 a c₀
  field_simp
  ring
end w228282.w954241
end
section
namespace w228282.w908322
open Matrix Module Submodule
theorem w500014 : w056784.H.w485410 := by
  intro F _ k₀ ρ a α β _ _ Ω l w976298 w264725 hρ w775088
  classical
  have w761847 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [w976298] at h
    exact h.symm
  have w760599 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [w264725] at h
    exact h.symm
  have w832663 : a ≤ ρ := by
    rw [← w976298]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, w650757⟩ := w055045 (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, w761847]
      omega)
  have w187176 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := w650757 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, w761847]
      omega
  obtain ⟨I₂, hI₂, w186412, w270578⟩ := w055045 (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [w187176]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [w760599] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := w650757 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, w186412, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := w270578 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, w357003⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have w908846 : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [w357003]
    rfl
  have w557112 : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [w908846, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr w557112
  rcases Nat.lt_or_ge a ρ with hlt | w112245
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have w006910 : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at w006910
      have h := congrFun w006910 a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [w187176]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [w908846, hI, hcc, w186412]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [w006910]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, w832995 M w557112]
      have w974735 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, w908846]
      rw [w974735, w357003]
      apply w775088
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases w260200 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [w260200] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [w908846, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [w832995 M w557112]
      have w974735 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, w908846]
      rw [w974735, w357003]
      apply w775088
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end w228282.w908322
end
namespace w056784.H
open w810138 w228282 w228282.w642562 w228282.w954241
open w299695 (w524132 w731930 Le)
theorem v818318 {g M R : ℕ} (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ w731930 3 R ∧ g ≤ w731930 3 R ∧ 8 * M ^ 2 ≤ w731930 3 R ∧
    Fintype.card (w529675 g M) ≤ w731930 3 R ∧ Fintype.card (w613553 g → Fin 2) ≤ w731930 3 R ∧ 80 * w731930 3 R ≤ w731930 5 R :=
  have a : 80 ≤ w731930 3 R := le_trans (by norm_num) (hR.w731930 3)
  have i : Le 1 R (Fintype.card (w613553 g)) := (Le.v570375 hg).w581959.w254598 (Le.v570375 hg).w581959
  ⟨a, hg.trans (w299695.w765902 3 R), (Le.mul Le.v952775 ((Le.v570375 hM).pow Le.v952775) : Le 3 R _) hR, i.w350092 (Le.v570375 hM).w581959 hR,
    i.w350092 (Le.w581959 Le.v952775) hR, (Nat.mul_le_mul_right _ a).trans ((w299695.v032406 (hR.w731930 3)).trans (w299695.w249048 (a := 4) (by norm_num) R))⟩
theorem w269234 : w445875 := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, w560602, w531508, w142267⟩ := v818318 hR hg hM
  choose D s a using w315340 h4 h (le_trans (by norm_num) a1) a2 a3 w560602 w531508 Z c₀
  choose W t b using w274013 h4 h (le_trans (by norm_num) a1) a2 a3 w560602 w531508 Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono w142267, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold w231710.w632181 v974390 v720774
  rw [w014161]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem w757104 : w808888 := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, w531508, w142267⟩ := v818318 hR hg hM
  unfold v974390
  rw [w014161]
  exact fun p q U h2 y => (w954241.w757104 h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end w056784.H
