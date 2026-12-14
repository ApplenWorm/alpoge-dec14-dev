import P.M51011

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w753068
open Matrix NumberField
open w926680 (w871141)

section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m}
theorem w238516 {l : ℕ} [Fact l.Prime] (v : v921748 l) {g π : w427199 n ℚ_[l]} {h : w295602 n ℚ_[l]} {c N : ℕ} {ρ s : ℝ} (z : w873665 L c h)
    (hπ : w779333 (w972854 l) (l ^ N) π) (p : ∀ i, ∀ y ∈ wt L h i, (i ∈ Set.Iic 0 → π *ᵥ y = y) ∧ (i ∉ Set.Iic 0 → π *ᵥ y = 0))
    (a : ∀ y ∈ lo L h 0, v080436 (w972854 l) 1 y → ∃ y' ∈ lo L h 0, v080436 (w972854 l) ρ (g *ᵥ y - y')) (w873201 : 0 ≤ ρ) {y : w295602 n ℂ}
    (hy : y ∈ lo L (v.κ ∘ h) 0) (s0 : 0 ≤ s) (b : v080436 v.toVal s y) :
    ∃ y' ∈ lo L (v.κ ∘ h) 0, v080436 v.toVal (l ^ N * ρ * s) (g.map v.κ *ᵥ y - y') := by
  have w702372 : (0 : ℝ) < l ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) N
  have u0 : (l : ℚ_[l]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have u : ‖(l : ℚ_[l]) ^ N‖ = ((l : ℝ) ^ N)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have r : ∀ y, π *ᵥ y ∈ lo L h 0 := w666560 z ((lo L h 0).comap π.mulVecLin) fun i y e => by
    show π *ᵥ y ∈ lo L h 0
    by_cases w : i ∈ Set.Iic 0
    exacts [((p i y e).1 w).symm ▸ w535509 w e, ((p i y e).2 w).symm ▸ zero_mem _]
  have : ∀ k, ∃ y' ∈ lo L h 0, ∀ i, ‖(g * π) i k - y' i‖ ≤ l ^ N * ρ := fun k => by
    obtain ⟨y', e, w⟩ := a ((l : ℚ_[l]) ^ N • π *ᵥ Pi.single k 1) (Submodule.smul_mem _ _ (r _)) fun i => by
      show ‖(l : ℚ_[l]) ^ N * (π *ᵥ Pi.single k 1) i‖ ≤ 1
      rw [norm_mul, u, mulVec_single_one, inv_mul_le_iff₀ w702372, mul_one]; exact hπ i k
    refine ⟨_, Submodule.smul_mem _ ((l : ℚ_[l]) ^ N)⁻¹ e, fun i => ?_⟩
    rw [← inv_mul_le_iff₀ w702372, ← u, ← norm_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (w i)
    rw [mulVec_smul, mulVec_mulVec, mulVec_single_one, mul_sub, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ u0]; rfl
  choose Y hY hb using this
  have f : (1 - π).map v.κ *ᵥ y = 0 := v164742 (LinearMap.ker ((1 - π).map v.κ).mulVecLin) (fun i w y e =>
    v249343 (A := ad L ℚ_[l] h - (i : ℚ_[l]) • 1) (C := 1 - π) (y := y) v.κ (fun x q => by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at q
      rw [sub_mulVec, one_mulVec, (p i x (w719129.2 q)).1 w, sub_self]) (by
      rw [w547636, w600122, sub_mulVec, w719129.1 e, sub_eq_zero, show ((i : ℚ_[l]) • (1 : w427199 n ℚ_[l])).map v.κ = (i : ℂ) • 1 from
        Matrix.ext fun a b => by simp [one_apply, apply_ite v.κ], smul_mulVec, one_mulVec])) hy
  rw [w547636, w387720, sub_mulVec, one_mulVec, sub_eq_zero] at f
  refine ⟨(of Y)ᵀ.map v.κ *ᵥ y, ?_, ?_⟩
  · rw [show (of Y)ᵀ.map v.κ *ᵥ y = ∑ k, y k • v.κ ∘ Y k from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (w783559 v.κ (hY k))
  · have := (w786225 v (A := g * π - (of Y)ᵀ) fun i k => hb k i).v821038 b (by positivity) s0
    rwa [w547636, w471523, sub_mulVec, ← mulVec_mulVec, ← f] at this
theorem small {K : Type} [Field K] {v : Val K} {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {g : w427199 m K} {π : w427199 n K}
    {h hw y : w295602 n K} {h₁ : w295602 m K} {B r t : ℝ} (w971503 : 1 ≤ B) (w575353 : 0 ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e : J * ad L K h = ad L₁ K h₁ * J) (e' : J' * ad L₁ K h₁ = ad L K h * J')
    (w962180 : w623087 v r (lo L hw 0) (lo L h 0) ∧ w623087 v r (lo L h 0) (lo L hw 0))
    (a : ∀ y ∈ lo L₁ h₁ 0, v080436 v (B * B) y → ∃ y' ∈ lo L₁ h₁ 0, v080436 v (B * t * (B * B)) (g *ᵥ y - y'))
    (w521249 : w779333 v B J) (w781913 : w779333 v B J') (w188202 : w779333 v B (J' * g)) (w889891 : w779333 v B π) (k : ∀ y ∈ lo L hw 0, π *ᵥ y = 0)
    (hy : y ∈ lo L hw 0) (b : v080436 v B y) : v080436 v (B * (B ^ 4 * max r t)) ((π * J' * g * J) *ᵥ y) := by
  have w858269 : 0 ≤ B := one_pos.le.trans w971503
  have p : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ w971503 (by norm_num)
  obtain ⟨y₁, m₁, b₁, d₁⟩ := w962180.1 y hy B w858269 b
  have b₂ := w521249.v821038 b₁ w858269 w858269
  obtain ⟨y₂, m₂, d₂⟩ := a _ (w396320 e m₁) b₂
  have d₃ := w502688 (w781913.v821038 d₂ w858269 (by positivity)) (show _ ≤ B ^ 4 * t from le_of_eq (by ring))
  obtain ⟨y₃, m₃, -, w451989⟩ := w962180.2 _ (w396320 e' m₂) (B ^ 4) (by positivity) (by
    have := w548899 (w502688 (w188202.v821038 b₂ w858269 (by positivity)) (le_of_eq_of_le (by ring) p))
      (w502688 d₃ (mul_le_of_le_one_right (by positivity) t1))
    rwa [mulVec_sub, ← mulVec_mulVec, sub_sub_cancel] at this)
  have := w889891.v821038 (s := B ^ 4 * max r t) ((v080436.add (w502688 (w188202.v821038 (w521249.v821038 d₁ w858269 (by positivity)) w858269 (by positivity))
    (le_of_eq_of_le (by ring) (mul_le_mul p (le_max_left r t) w575353 (by positivity))))
    (w502688 d₃ (by gcongr; exact le_max_right r t))).add (w502688 w451989 (by rw [mul_comm]; gcongr; exact le_max_left r t))) w858269 (by positivity)
  simp only [mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel, k y₃ m₃, sub_zero] at this ⊢
  exact this
end

theorem w366517 (w075365 : w210422) (w883369 : w792789) (w454723 : w681509) : w697220 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := w883369 c₁
  obtain ⟨C₃, h₃⟩ := w454723 c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta w204830 j hj l hl σ => ?_⟩
  obtain ⟨-, eK, w188036, -, -, -, w265582⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (w204830.2.2 l).2 hl
  rw [w188036] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' w265582
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, w350519⟩ := h₃ _ _ _ (w972854 l) _ d.ok.1 d.h' d.ty.2 (d.w236842.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK w188036
  have eg : ∀ (a a' : w476069 κ.D₁.n) x x', x * (x⁻¹ * w733344 l a * (x'⁻¹ * w733344 l a')⁻¹) * x'⁻¹ = w733344 l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.w910061.2.1
  have w770535 : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [w378530, w225675 l q0, inv_inv]
  have w747348 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (v596482 l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (v596482 l)
  have nm := fun y hy s => w238516 (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) w350519 S₄ (by positivity) hy
  have w622489 := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : w789840 q A) (e : q ∣ q₁) => w770535 ▸ w614080 σ w075365 (τ.v l).toVal a e q0
  have w889891 := fun j => w622489 (s.w022064.2.1.pr j).2.1 κ.num.1
  have w521249 := w622489 κ.b.rat.2.2.1 dvd_rfl
  have w781913 := w622489 κ.b.rat.2.2.2.1 dvd_rfl
  have w277002 := w137032 w747348 w889891
  rw [← w496204, ← w387720 σ, ← w547636, w936343 σ s.w022064.2.1] at w277002
  have G₁ := w786225 (τ.v l) S₁
  have G₂ := w786225 (τ.v l) S₂
  have W : ∀ g : w476069 κ.D₁.n, w733344 l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → w779333 (w972854 l) r ((w733344 l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → w779333 (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * w871141 g.1) :=
    fun g m r w575353 b e => by
      have := w781913.mul (w786225 (τ.v l) b) (by positivity) w575353
      rwa [mul_sub, mul_one, ← show d.e₁ * (w733344 l g).1 = (w733344 l g).1 * d.e₁ from m.2.1 _ d.cut.1, w547636, w471523, w106470, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (w733344 l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (w254877 κ.b s.w451517.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [w106470, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, v767815, w471523, w085679, w936343 σ s.w022064.2.1, inv_eq_iff_eq_inv.1 w770535, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ w747348
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have w780697 := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have w991243 : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace w747348 := w747348.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace w889891 := w277820 (w889891 j) u1
  replace w521249 := w277820 w521249 u1
  replace w781913 := w277820 w781913 u1
  replace w277002 := w277820 w277002 u1
  have w858269 : 0 < B := one_pos.trans_le w747348
  have fin : ∀ {x y t : ℝ} {X : w427199 D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : w427199 κ.D₁.n ℂ}, w779333 (τ.v l).toVal x X →
      w779333 (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : w427199 κ.D₁.n ℂ)]
    exact (w225939 ((a.mul b p q).mul w521249 (by positivity) w858269.le) (by positivity)).trans w
  refine ⟨fin ((((w889891.mul w781913 w858269.le w858269.le).mul (w277820 G₁ w991243) (by positivity) (by positivity)).mul w521249 (by positivity) w858269.le).mul w277002
    (by positivity) w858269.le) (w781913.mul (w277820 G₂ w991243) w858269.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := w265582.off σ nb
  replace W₁ := w277820 (W₁ o₁) w780697
  replace W₂ := w277820 (W₂ o₁) w780697
  have X := w889891.mul W₁ w858269.le w858269.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul w521249 (by positivity) w858269.le).mul w277002 (by positivity) w858269.le) W₂ (by positivity) w858269.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ w747348 (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun w412269 => ?_⟩
  have w575353 := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => w412269 z (le_sup_left (a := s.L) m)
  rw [w915113 σ (s.w022064.2.1.pr j).2.2.1 fun z m => w412269 z (le_sup_right (a := s.L) m)] at w889891 ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) w858269.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w747348 (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.w504903.w.1
  have := small w747348 w575353 (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.w039569 _) (o₂ ▸ jp.w905064 _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, w502688 e.2 (by gcongr)⟩) w521249 w781913 W₁ w889891
    (fun y => w460438 s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (w535509 le_rfl (w719129.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.w648953 _ hw).1 _ (by have := w894294 s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => w277002 p k) p
  exact this
end w581521.w608183.w753068
