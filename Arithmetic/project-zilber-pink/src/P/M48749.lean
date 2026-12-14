import P.M03930
import P.M64142
import P.M48485

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105176
open w581521 w581521.w063846 w581521.L w581521.w234091.v747052 Matrix Filter Topology MvPolynomial
open W (w039537 w921278 w093127)
open w926680 (w380327 w816164)
open w964983.P (w902096)
open w234091 (w277309 w680328)
variable {D : w063846} {β β' : w427199 D.n ℚ} {d d' M : ℕ}

theorem w029846 (h : ∀ i j, (β i j).den ∣ d) : ∃ A : w427199 D.n ℤ, w277309 A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem w391106 (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (w343542 β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.w499190 (M * (d * d'))) :
    ∃ δ ∈ D.w499190 M, w656176 ℝ δ * w343542 β = w343542 β * w656176 ℝ γ := by
  obtain ⟨A, a⟩ := w029846 a
  obtain ⟨B, b⟩ := w029846 b
  have o : ∀ (c : ℕ) (Z : w427199 D.n ℤ), w277309 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • w277309 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.w499190 (M * (d * d')), ∃ G : w427199 D.n ℤ, w217210 M G 1 ∧ w277309 G = β * w430843 γ * β' := fun γ g => by
    choose Z z using (((w229411 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : w430843 γ = w277309 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg w277309 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, w418333, w418333, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : w277309 G * β = β * w430843 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := w096662 (by
    rw [w418333, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show w430843 γ * w430843 γ⁻¹ = 1 from (w619373 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have w109143 := (((w229411 D _).1 γ).1 g).1
  have s' : w656176 ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : w473129 D.n) * w343542 β = w343542 β * w656176 ℝ γ := by
    have q : ∀ γ : w473129 D.n, w656176 ℝ γ = w343542 (w430843 γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← w932100, ← w932100]; exact congrArg w343542 s
  refine ⟨_, ((w229411 D M).1 _).2 ⟨⟨fun x => w096662 ?_, ?_⟩, c⟩, s'⟩
  · rw [w418333, w418333, w762510, w762510, w680328, f]
    exact w120012 (w994220 h i i') (w120012 ((w229411 D M).2 γ w109143).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ w109143.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem w903219 {g : w427199 D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : w295602 D.n ℝ → ℂ} (m : f ∈ D.w414667) (a : D.w750543 fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.w414667 := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem w721173 (w595371 : w926680.w738794) (tr : w926680.w975152) (D : w063846) (α : w427199 D.n ℚ) (N : ℕ) (h : D.v463352 D α) (a : w921278 N α) (b : w921278 N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.w387038 M k f →
      (D.w387038 (M * q) k fun y => j y ^ k * f (w039537 α y)) ∧ ∃ g, D.w387038 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (w039537 α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', w761428, w282388, b⟩ := b
  obtain ⟨α', i, i'⟩ := w786551 h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, w343542 α' *ᵥ w343542 α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← w932100, i', w261683, one_mulVec]
  obtain ⟨w723868, -, -, ho, j, w630743, w367541, w030712, w437510⟩ := tr D D (w343542 α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (w984431 h).1.1)).trans
    (Fintype.card_fin _), rfl, w381899 h.2.2, h.2.2.2 _ w964983.P.w350410⟩
  have w818528 : (w343542 α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← w723868.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have w271445 : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((w595371 D y m).2.2.1 y m).2.1 (by rw [(w595371 D y m).2.1, ← (w030712 y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.w499190 L, w656176 ℝ δ * w343542 α = w343542 α * w656176 ℝ γ → ∀ y ∈ D.X, v089970 δ (w343542 α *ᵥ y) = w343542 α *ᵥ v089970 γ y ∧
      D.w825404 (w656176 ℂ δ) (w343542 α *ᵥ y) * j y = j (v089970 γ y) * D.w825404 (w656176 ℂ γ) y := fun γ δ m e y hy => by
    have u := (((w229411 D _).1 δ).1 m).1
    have := (w437510 _ _ e).2.2 ⟨w964983.P.w293054 u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [w926680.w917840, w656176, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 w761428, (Nat.mul_le_mul d1 w282388).trans_eq (sq N).symm, fun y m => inv_ne_zero (w271445 y m),
    fun M k f m => ⟨⟨(w902096 D).mul_mem ((w902096 D).pow_mem w367541 k) (w903219 w723868.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (w343542 α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := w391106 h.2.2.1 w723868.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := w271445 _ (((((w229411 D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (w343542 α *ᵥ _) = _ * (_ * f (w343542 α *ᵥ _))
    rw [← e1, m.2 δ g' _ (w723868.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (w271445 y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (w902096 D).mul_mem ((w902096 D).pow_mem w630743 k) m.1
    exact w903219 (fun y hy => w818528.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := w723868.surjOn hx
    obtain ⟨γ, g', e⟩ := w391106 (w994220 h.2.2.1 i i') w818528 i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (w343542 α * _), ← w261683, ← i', w932100, mul_assoc, ← mul_assoc (w656176 ℝ γ), e, ← mul_assoc, ← mul_assoc, ← w932100, i, w261683,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (w343542 α' *ᵥ w343542 α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (w271445 y hy))]

theorem w953442 (hc : Lie.w725101) (D : w063846) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.w499190 3, p.2 = v089970 γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := w964983.P.w963821 (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : w473129 D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : w473129 D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - v089970 γ y ≠ 0 =>
    (show ContinuousAt (fun p : w295602 D.n ℝ × w295602 D.n ℝ => p.2 - w656176 ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((w229411 D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem w091414 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem w985149 {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem w531640 (bs : w006228) (w379032 : w569026.w219593) (D : w063846) (k : ℕ) (κ : Type) [Fintype κ] (u : w295602 D.n ℝ → κ → ℂ) (w450000 : 0 < k)
    (h : ∀ j f, D.w387038 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, w816164 D Γ Y → w380327 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, w579066, w338389⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (w338389 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 w450000)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 w450000)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, w579066.ne', w450000.ne'] using (t y hy).antisymm (by simp [z, w579066.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := w379032 D 3 w r θ three_pos dvd_rfl w579066 (fun i => mul_one w ▸ (w338389 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (w338389 k f).1 m; ⟨_, fun y hy => e y hy ▸ w091414 p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.w409063 D (w093127 1) := fun y m => ⟨m, by rw [show w093127 1 = 1 from w261683, one_mulVec]⟩
  have m := (w902096 D).pow_mem (show f ∈ D.w414667 from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, w042049⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, w858269, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, w465394, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    w985149 (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact w091414 (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using w042049 y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ w579066.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) w579066.ne')

end w399838.w561525.w105176
