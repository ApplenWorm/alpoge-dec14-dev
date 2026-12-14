import P.M98129

set_option autoImplicit false
noncomputable section
namespace w399838.w059462
open Matrix Complex Metric MeasureTheory w581521 w581521.w260169 Filter
open W (w997872 w409063 w056596 w225675)
open w926680 (w770535 v974390 w917840 w975152 w738794 v508713 w934137 w311168 w523590 v880193)
open w964983 (v376252 w731612 w379299 v930430)
open w964983.P (w744003 w088943)
open w569026.Std (w929911 w263372 w612121 w933535)
open Real (exp_pos exp_le_exp)

theorem v729578 (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem w270218 {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem w496045 {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (v729578 _).trans (v729578 _)⟩
theorem v952775 {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (w270218 h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := w270218 (h.trans (v729578 C))
  have w763874 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have w862646 : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have w926895 : 64 ≤ E := by linarith
  have w465394 : 0 < E := by linarith
  have w694113 := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans w763874).trans w694113
  have w314287 : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have w806917 : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have w858269 : 0 < B := by rw [hB]; positivity
  have w555645 : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) w465394.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans w694113)
  have w537404 := (v729578 E).trans w694113
  replace w862646 := w862646.trans w694113
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear w763874 w694113 hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have w740591 : 4 ≤ V := by linarith
  have w105420 : 0 < V := by linarith
  have w450000 : (0 : ℝ) < k := (pow_pos w105420 _).trans_le w806917
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos w105420 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt w450000.le, mul_inv_cancel₀ w450000.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right w806917 (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le w105420.le, w857491 w740591 s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w555645 t0.le) (pow_pos w105420 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [w857491 w740591 s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (w926895.trans w537404) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : w063846} {gp : v508713} {c k R : ℕ} {η : ℝ} {t : Fin 2 → w427199 D.n ℝ}
theorem w953220 (cn : w731612) (tr : w975152) (gp : v508713) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (H : w612121 c η (w744003 hy) y t) : w612121 c η D y t :=
    fun k w484959 Γ Ω ι _ s l f w => by
  have w417174 := w088943 hy
  have w659517 : w997872 (w744003 hy) = w997872 D := by unfold w997872 w379299; rw [w417174]; rfl
  have w772004 : w409063 (w744003 hy) = w409063 D := by unfold w409063; rw [w417174]
  have w164545 : w056596 (w744003 hy) = w056596 D := by unfold w056596; rw [w417174]; rfl
  obtain ⟨-, -, -, w561525, j, w630743, w367541, w030712, w276988⟩ := tr (w744003 hy) D (1 : w427199 D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, w417174] at w561525 w030712 w276988
  have w271445 : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (w744003 hy)).2.2.2.2
    exact (b x (w417174.ge m)).1.ne (by rw [← (w030712 x m).1, z]; simp)
  have w962180 : ∀ (F F₁ : w295602 D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → w225675 D k F x = w225675 (w744003 hy) k F₁ x := fun F F₁ x m e => by
    rw [w225675, w225675, e, ← (w030712 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have w511031 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (w271445 x m), one_pow, mul_one]
  have w011772 := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have w403562 : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.w825404 (v930430 D γ) x * j x = j (v089970 γ x) * (w744003 hy).w825404 (v930430 D γ) x := fun γ m =>
    (w276988 (L.w656176 ℝ γ) (L.w656176 ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (w011772 γ m)
  obtain ⟨u, u1, w780697, w991243⟩ := H k w484959 Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [w772004, w659517]; exact w.cls, by rw [w659517]; exact w.den,
    by rw [w772004, w659517, w164545]; exact fun h m o a p x q r => (w.w442782 h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [w659517, w417174]; exact w.grp, by rw [w164545]; exact w.fin, by
      rw [w772004]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (w271445 (v089970 γ.1 x)
        ((w011772 _ γ.2).2 x m.1))) ((w511031 _ _ ((w011772 _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show v930430 (w744003 hy) γ.1 = v930430 D γ.1 from rfl, ← w403562 _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← w511031 a x m.1],
    by rw [w772004]; exact fun a => ⟨w933535 ((w561525 _).1 (w.w236842 a).1) w367541.1 k, fun x m => (w962180 _ _ x m.1 (w511031 a x m.1)).ge.trans ((w.w236842 a).2 x m)⟩⟩
  rw [w417174] at w780697
  rw [w772004, w164545] at w991243
  refine ⟨fun x => u x * j x ^ k, (w561525 _).2 (w933535 u1 w630743.1 k), fun x m => ⟨(w962180 _ _ x m rfl).trans_le (w780697 x m).1, fun γ n => ?_⟩,
    fun a x m o => (w962180 _ _ x m.1 ?_).trans_le (w991243 a x m o)⟩
  · beta_reduce
    rw [(w780697 x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show v930430 (w744003 hy) γ = v930430 D γ from rfl, ← w403562 γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← w511031 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : w467740 (v527414 gp D) D.X e d} {μ : w295602 D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = w253539 D)
  (hq : ∀ x z, S.q x z = √(v974390 D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem w552296 {ν : Seminorm ℝ (w295602 D.n ℝ)} (hν : ∀ v, ν v ^ 2 = w770535 D D.y₀ v) (h : w934137 D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ w409063 D (t i))
    (hl : ∀ f, D.w750543 f → S.w361910 fun x => f x) {r : ℝ} (w575353 : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (w473129 D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : w263372 c η D D.y₀ t k Γ Ω s l f) :
    S.w103826 {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ w409063 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have w580876 : ∀ g : v527414 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (v817048 g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((w580876 _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b w537118 w582664 u hu v w573381 fa fb x hx q => ?_, fun a => hl _ (w.w236842 a).1⟩
  · obtain ⟨a, rfl, α, m, w915672, w905775⟩ := w.den g.1 g.2 (w580876 g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : v527414 gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, w915672⟩
    have := mul_le_mul_of_nonneg_left (w905775 v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, w929911 (w425014 g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      w770535 D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * w770535 D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (w425014 u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← w929911 (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have w456038 := (hN _ _).1 hu z
    have w475049 := (hN _ _).1 hu (t (s a) *ᵥ z)
    have w303567 := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have w824431 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at w475049 w303567
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at w824431
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, w929911 (w425014 g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have w353047 : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left w353047 w575353]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, w580876] at q
  obtain ⟨z, w617143, w020316, w209388, w574720⟩ := w.w442782 g.1 g.2 (w580876 g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨w537118, n 0 a w537118 u hu fa⟩, w582664, n 1 b w582664 v w573381 fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at w574720
  exact ⟨⟨z, w209388⟩, ⟨w617143 0, w617143 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, w574720⟩, w020316⟩
theorem w314679 (cn : w731612) (w130284 : v783488.w832119) (w292208 : w738794) (ha : w311168) (ke : w220639) (w597550 : w102596 R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.v405338 (fun g x => w917840 D g x) fun x => v376252 D x) (t0 : 0 < τ) {B : ℝ} (w971503 : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : w523590 D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.w750543 U ∧ ∀ h : v527414 gp D,
      ‖U (h • S.y).1 / w917840 D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = w917840 D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : v527414 gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * w917840 D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / w917840 D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := w130284 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨w456038, w475049, w303567, w824431⟩ := ke D ν R hν w597550 k hk
  replace w824431 := w824431 _ (one_le_pow₀ w971503 (n := 2))
  let _ : MeasurableSpace (v527414 gp D) := borel _
  have : BorelSpace (v527414 gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := v186732 (gp := gp) hν
  have c0 := S.v130047
  have w858269 := one_pos.trans_le w971503
  have w223984 : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at w456038
  simp only [em.setIntegral_map, em.integral_map] at w475049 w303567 w824431
  rw [← w223984] at w456038 w475049 w303567 w824431
  obtain ⟨u, u1, w780697⟩ := J.proj (v512875 cn w292208 J w223984) (w353001 em) (w929975 hA) (w723868 cn hq) (w645499 w292208 hA w223984) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos w858269 t0) w456038 w475049 w303567 (le_trans (setIntegral_mono_set w456038.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((w433707 t2 t0 w858269).2 o)))) w824431) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (w964983.P.w733708 ch).2 fun v w573381 => ?_, by simp only [ex]; exact w780697⟩
  obtain ⟨r, w575353, r1, K, K1, K2, w513889⟩ := w964983.P.w305471 ch w573381
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(v974390 D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (w513889 ha)⟩, fun _ => rfl⟩, ⟨w253539 D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T w575353 (fun g => (((w964983.P.w733708 ch).1 (w964983.P.w006277 cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (w917840 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, w513889 ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v w575353) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem w760841 (cn : w731612) (w130284 : v783488.w832119) (tr : w975152) (w292208 : w738794) (gp : v508713) (ha : w311168) (ap : w394847) (hn : w108477) (ke : w220639) (h : w934137 D t)
    (w597550 : w102596 R D.n) (am : w056814 R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : w612121 c η D D.y₀ t :=
    fun k w484959 Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := w817237.w111197 (w964983.P.v749107 (w253539 D).2).2
  obtain ⟨n1, w570428, w074350⟩ := w496045 w597550.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := w836139 tr w292208 gp cn hn h w597550 am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (v729578 _).trans hc
  have hk := hc.trans (Nat.cast_le.2 w484959)
  have P := fun τ t2 => w314679 (τ := τ) hy hq t2 cn w130284 w292208 ha ke w597550 ((((v729578 _).trans (v729578 _)).trans (v729578 _)).trans hk) hA J
  rw [← hC] at w570428 w074350 hc hk Q P
  have c0 := S.v130047
  have c1 := S.c1
  have w465394 := exp_pos S.c
  have w926895 : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (w270218 w570428))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (w270218 (w570428.trans (v729578 _)))).trans (v729578 _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, w456038, hε⟩ := v952775 w570428 Q.w382967 ((Nat.cast_le.2 w597550.2.1).trans w074350) hk rfl
  have w588463 : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left w465394.le (by linarith)
  obtain ⟨-, -, a2, a3, w560602, w531508, -⟩ := Q.w365333 (le_trans (by linarith) w588463) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have w823203 : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, w857491 Q.w905775 s0.le (show 0 < 17 by omega)]
  have w512593 : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) w588463) rfl s0 hδ s1 t0 t1 (w552296 hy hq w456038 hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right w074350 w512593.le, mul_pos c0 w512593]) (by nlinarith) w) J hV hε w456038 fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.w236842 a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w579066 x).1.le k)] at this
  clear hε hV a2 a3 w560602 w531508 s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have w858269 : 0 < ‖B‖ := by linarith
  have w971503 := norm_pos_iff.1 w858269
  obtain ⟨Φ, m1, w066881, w356495⟩ := v054334 hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, w179229⟩, w780697⟩ := P τ w456038 t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos w465394 t0)]) m1 w066881
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (w179229 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m w976298 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.w225675 g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (w780697 g).1 (by positivity)
  · let γ' : v527414 gp D := ⟨L.w656176 ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : v527414 gp D) (x : D.X), (((γ' * g) • x).1 ∈ w409063 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ w409063 D (l a)) ∧
        ((g • x).1 ∈ w409063 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / w917840 D (γ' * g).1 x ^ k =
          f a (g • x).1 / w917840 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show w917840 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨v817048 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.v164908 γ' (g • x))))⟩
    have := (w780697 γ').2.1 (fun g => (w356495 (γ' * g)).trans ((w356495 g).trans (congrArg w996693 ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => w976298 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have w582664 : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.w806159 o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.w113164 a o').1⟩
  have w747348 := (w780697 g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono w582664).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, w087246, w105579⟩, w358612⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right w588463 t0.le))
    rw [w356495 (g * g')]
    refine w229263 ⟨_, a, x, w087246, w105579, rfl⟩ (pow_ne_zero k (J.v164908 g' S.y)) ?_
    rintro _ ⟨a, x, w087246, w105579, rfl⟩
    obtain ⟨w862949, w343697⟩ := w358612 a x w087246 w105579
    refine ⟨by rw [norm_div, div_le_iff₀ w858269]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right w343697 w858269.le
  have w583709 := ((p2 1 (by rw [one_smul, S.v385319]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.v385319]; positivity)).2
  have w462446 := (J.w225675 g (f a (g • S.y).1) k).symm.trans_le ((w.w236842 a).2 _ m)
  refine (J.w225675 g _ k).trans_le ?_
  rw [show w917840 D (1 : v527414 gp D).1 S.y = 1 from J.v122109 _, one_pow, mul_one, mul_one, one_smul, S.w623803] at w583709
  simp only [Pi.sub_apply]
  beta_reduce at w747348
  generalize φ 0 = P, w917840 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at w747348 w583709 w462446 ⊢
  have w810668 : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one w858269]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have w355749 : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right w926895 w465394.le]
  have w623347 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := w747348.trans ((add_le_add le_rfl (mul_le_mul w355749
    (add_le_add le_rfl w810668) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ w858269, ← norm_mul, sub_mul, div_mul_cancel₀ _ w971503, div_mul_eq_mul_div] at w623347
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem w411932 : w049642 := fun cn w130284 tr w292208 gp ha ap hn ke D y t η R c w597550 i h am hη hc =>
  have e := w088943 (i 0).2.2.2
  w953220 cn tr gp (i 0).2.2.2 (w760841 (D := w744003 (i 0).2.2.2) cn w130284 tr w292208 gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ w597550 am hη hc)
end w399838.w059462
