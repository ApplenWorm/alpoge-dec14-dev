module
public import P.M93813
public import P.M93434
public import P.M53852
public import P.M22490
public import P.M58271
public import P.M14001
import all P.M04658
import all P.M89181
import all P.M22490

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p} {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : v167553 p → Fin r → Fin r → w012249 p} {R : v167553 p → ℍ → ℍ → ℂ}

theorem w610626 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [H.w019863, g.2]; simp

theorem w699184.w163620 (h : w699184 c m₀ N₀ t A r b β n m R) (ψ : v167553 p) (g₁ g₂ : SL(2, ℤ)) (τ₁ τ₂ : ℍ) (hψ : ψ.w231743 t) :
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ := by
  have e : v040221 p (1 : SL(2, ℤ)).1 = 1 := by simp
  have h1 := h.w635701 ψ g₂ 1 τ₁ τ₂ hψ
  have h2 := h.w635701 ψ 1 g₁ τ₁ τ₂ hψ
  rw [e, one_smul] at h1 h2
  exact ⟨h1, h2.symm⟩

theorem w778826.w953137 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {k : ℕ} (hk : 0 < k) (X : w892617 p) :
    0 ≤ c ψ (-(k : ℤ)) X ∧ c ψ (-(k : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X k := by
  obtain ⟨-, -, -, w800715, hcong, -, w920755, -⟩ := H.2.2 ψ hψ
  have := w716387 t.1 t.2 ψ X k
  by_cases a : k ≤ m₀ ∧ (k : ZMod p) = X.det
  · exact ⟨Int.cast_nonneg_iff (R := ℝ).1 (le_trans (by positivity) (w920755 k X hk a.1 a.2).1), (w920755 k X hk a.1 a.2).2⟩
  · rw [show c ψ (-(k : ℤ)) X = 0 from (not_and_or.1 a).elim (fun a => w800715 _ _ (by omega))
      fun a => hcong _ _ (by simpa using a)]
    exact ⟨le_rfl, by push_cast; positivity⟩

theorem w910302 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) :
    0 ≤ w205162 c ψ a x d ∧ (w205162 c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  refine ⟨(H.w953137 hψ (Nat.mul_pos ha hd) _).1, fun h => ?_⟩
  have : a * d ≤ m₀ := not_lt.1 fun k => h ((H.2.2 ψ hψ).2.2.2.1 _ _ (neg_lt_neg (by exact_mod_cast k)))
  exact ⟨by nlinarith, by nlinarith⟩

theorem w277866 (k : Fin 2) (ψ : w892617 p) :
    ∃ ω, ‖ω‖ = 1 ∧ w021741 p (fun τ => w510283 k ψ τ / ModularForm.discriminant τ) ω := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hΔ : w021741 p (fun τ => ModularForm.discriminant τ) 1 := by
    simpa using w345470 (p := p) (k := p) 0 one_pos one_pos one_ne_zero fun τ => by
      simp [w646569]
  obtain ⟨a, b, d, ha, hd, ω, hω, he, hD⟩ : ∃ a b d : ℕ, 0 < a ∧ 0 < d ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      (w510283 k ψ = fun τ : ℍ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ∧
      ∃ k : ℕ, ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k := by
    by_cases h : ψ 1 0 = 0
    · refine ⟨p, 0, 1, hp0, one_pos, 1, one_pow _, by funext τ; simp [w510283, h], p * p,
        fun τ => ?_⟩
      rw [pow_mul, w646569]
      simp only [qParam, ← Complex.exp_nat_mul, one_mul]
      congr 1
      push_cast
      ring
    · set b := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hb
      refine ⟨1, b, p, one_pos, hp0, Complex.exp (2 * π * Complex.I * b / p), ?_,
        by funext τ; simp [w510283, h, hb], 1, fun τ => ?_⟩
      · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I b]
        congr 1
        field_simp
      · simp only [qParam, pow_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨l, hl⟩ := hD
  have w038838 : ω ≠ 0 := by
    rintro rfl
    simp [hp0.ne'] at hω
  rw [he]
  exact ⟨ω, Complex.norm_eq_one_of_pow_eq_one hω hp0.ne', by
    simpa [div_eq_mul_inv] using (w345470 b ha hd w038838 hl).mul hΔ.v308409⟩

theorem w385006 (k : Fin 2) (c : w708722 p) (N₀ : ℕ) (ψ : v167553 p) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (10 ^ 6 * N₀)) ∧ w021741 p (w200429 k c ψ N₀) L := by
  choose ω h1 h2 using fun l => w277866 (p := p) 0 (w582721 l)
  have hp := (Fact.out : p.Prime).pos
  refine ⟨_, ?_, (w021741.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul (w021741.v227210 fun l _ => (h2 l).pow _)⟩
  simp only [norm_mul, norm_prod, norm_pow, h1, one_pow, Finset.prod_const_one, mul_one, Complex.norm_natCast]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 hp) (by unfold ext; split_ifs <;> omega)

private theorem w172792 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) :
    ∃ Y B : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im → ‖w687274 c ψ τ₁ τ₂‖ ≤ B := by
  obtain ⟨C, K, hc⟩ := H.w138489
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun τ : ℍ => exp |K| * ‖qParam p τ‖) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty hp).norm.const_mul (exp |K|)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hlim.eventually (ge_mem_nhds one_half_pos))
  have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => (1 / 2) ^ (j + 1))
      Summable.of_finite g₁ (fun _ => zero_le_one) (fun j => by positivity)
  have g₄ := (Summable.mul_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left (3 / 2 * |C|)
  refine ⟨Y, _, fun τ₁ τ₂ h₁ h₂ => tsum_of_norm_bounded g₄.hasSum fun ⟨i, x, j⟩ => ?_⟩
  have hE : 1 ≤ exp |K| := Real.one_le_exp (abs_nonneg K)
  have k₁ : exp |K| * ‖qParam p τ₁‖ ≤ 1 / 2 := hY τ₁ h₁
  have k₂ : exp |K| * ‖qParam p τ₂‖ ≤ 1 / 2 := hY τ₂ h₂
  have l₁ : ‖qParam p τ₁‖ ≤ 1 / 2 := (le_mul_of_one_le_left (norm_nonneg _) hE).trans k₁
  have l₂ : ‖qParam p τ₂‖ ≤ 1 := by linarith [le_mul_of_one_le_left (norm_nonneg (qParam p τ₂)) hE]
  set y : ℂ := ZMod.stdAddChar x * qParam p τ₁ ^ (i + 1) * qParam p τ₂ ^ (j + 1) with hy
  have w286368 : ‖y‖ = ‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1) := by
    simp [hy, ZMod.stdAddChar_apply]
  have w740289 : ‖-y‖ ≤ 1 / 2 := by
    rw [norm_neg, w286368]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l₂)).trans
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans l₁)
  have w463900 := Complex.norm_log_one_add_half_le_self w740289
  rw [norm_neg, ← sub_eq_add_neg, w286368] at w463900
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg ((i : ℝ) + 1), sq_nonneg ((j : ℝ) + 1), Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j]
  have w639332 : ‖(w205162 c ψ (i + 1 : ℕ) x (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) := by
    rw [Complex.norm_intCast, ← pow_add, ← Real.exp_nat_mul, Nat.cast_add (i + 1), mul_comm _ |K|]
    refine (hc ψ hψ _ _).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_abs_self K
  rw [norm_mul]
  calc _ ≤ |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) *
          (3 / 2 * (‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1))) := by gcongr
    _ = 3 / 2 * |C| * ((exp |K| * ‖qParam p τ₁‖) ^ (i + 1) *
          (1 * (exp |K| * ‖qParam p τ₂‖) ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

private def w826277 (c : w708722 p) (ψ : v167553 p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * w205162 c ψ x.1 x.2.2 x.2.1).toNat

open Classical in
private theorem w745591 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) :
    w520912 c ψ m₀ = (∑ x ∈ w418389 p m₀ with w387988.v976404 x, w826277 c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      w205162 c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [w205162, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w805648]
  have hE : ∀ x ∈ (w418389 p m₀).filter w387988.v976404,
      ((w826277 c ψ x : ℕ) : ℤ) = 24 * w205162 c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [w418389, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (w910302 H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, w520912, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((w910302 H hψ h1 h1 0).2 h0).1
    simp [w418389, w387988.v976404, h1, this]
  · simp only [w418389, w387988.v976404, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem w729808 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (τ₁ τ₂ : ℍ) :
    w603106 c ψ m₀ τ₁ τ₂ ^ 24 / (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ =
      ∏ x ∈ w418389 p m₀, w343169 x τ₁ τ₂ ^ w826277 c ψ x := by
  classical
  simp only [w343169, div_pow, Finset.prod_div_distrib, ite_pow, one_pow]
  rw [w745591 H hψ, zpow_natCast, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    w603106, w418389, Finset.prod_product, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (w910302 H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [w826277, w335128, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

theorem w699184.w150139 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.w231743 t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem w699184.w796720 (h : w699184 c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem w699184.w623620 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.w231743 t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.w150139 hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.w796720 i z hz)

open Classical in
private theorem w012672 (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ w418389 p m₀ with w545077 τ₁ τ₂ x, w826277 c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := w172792 H hψ
  obtain ⟨Y₂, w513829⟩ := w229633
  obtain ⟨C, hC⟩ := h.agree ψ hψ
  refine ⟨max (max Y₁ Y₂) (max C 1), fun τ₁ τ₂ h₁ h₂ => ?_⟩
  simp only [max_lt_iff] at h₁ h₂
  replace w513829 := w513829 τ₁ τ₂ h₁.1.2.le h₂.1.2.le
  have w588651 : ∀ {Y : ℝ}, Y < τ₂.im → ∀ᶠ τ in 𝓝 τ₂, Y < τ.im := fun hY =>
    continuous_im.continuousAt.eventually (lt_mem_nhds hY)
  have w713276 : ∀ᶠ τ in 𝓝[≠] τ₂, w949631 τ₁ ≠ w949631 τ := by
    by_cases hj : w949631 τ₁ = w949631 τ₂
    · filter_upwards [nhdsWithin_le_nhds (w513829 hj).2.eq_zero_imp, self_mem_nhdsWithin] with τ h1 h2 h3
      exact h2 (UpperHalfPlane.ext (sub_eq_zero.mp (h1 (sub_eq_zero.mpr h3))))
    · exact nhdsWithin_le_nhds (w490665.continuousAt.eventually_ne (Ne.symm hj)
        |>.mono fun _ => Ne.symm)
  have w354342 : (fun τ => Complex.exp (w687274 c ψ τ₁ τ) ^ 24) =O[𝓝 τ₂] fun _ => (1 : ℂ) := by
    refine IsBigO.of_bound (exp B ^ 24) ((w588651 h₂.1.1).mono fun τ hτ => ?_)
    rw [norm_one, mul_one, norm_pow, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans (hB τ₁ τ h₁.1.1.le hτ.le)
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (12 * w220534 0 c ψ none) *
    (qParam p τ₁ ^ (-w070543 0 c ψ m₀) * qParam p τ ^ (-w070543 1 c ψ m₀)) ^ 24 *
    (w200429 0 c ψ N₀ τ₁ * w200429 1 c ψ N₀ τ) with hG
  have w568790 : ContinuousAt G τ₂ :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).continuousAt.mul (continuousAt_const.mul
        ((w385006 1 c N₀ ψ).choose_spec.2.w634477 τ₂ (by linarith [h₂.2.2])).continuousAt)
  have hP := IsBigO.finsetProd (s := w418389 p m₀) fun x _ =>
    (w920115 w513829 x).pow (w826277 c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ w418389 p m₀ with w545077 τ₁ τ₂ x, w826277 c ψ x := by
    refine (((w568790.tendsto.isBigO_one ℂ).mul w354342).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [w713276, nhdsWithin_le_nhds (w588651 h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← w729808 H hψ, w189312, w177813]
    simp only [hG]
    ring
  refine w674159 (h.w623620 hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem w908788 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {τ₁ τ₂ : ℍ}
    {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    (hs : ∀ X ∈ s, w891620 X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) :
    ∑ X ∈ s, (24 * w335448 c ψ X).toNat ≤
      ∑ x ∈ w418389 p m₀ with w545077 τ₁ τ₂ x, w826277 c ψ x := by
  set ι : Matrix (Fin 2) (Fin 2) ℤ → ℕ × ℕ × ZMod p := fun X =>
    ((X 0 0).toNat, (X 1 1).toNat, (X 0 1 : ZMod p)) with hι
  have key : ∀ X ∈ s, ∃ (a d : ℕ) (y : ℤ), X = !![(a : ℤ), y; 0, d] ∧ 1 ≤ a ∧ 1 ≤ d ∧
      a * (τ₁ : ℂ) + y = d * τ₂ := fun X hX => by
    obtain ⟨⟨w557112, hc⟩, w754179, w783849⟩ := hs X hX
    rw [Matrix.det_fin_two, w754179, mul_zero, sub_zero] at w557112
    have w206190 : 0 < X 1 1 := (mul_pos_iff_of_pos_left w783849).mp w557112
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le w783849.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le w206190.le
    refine ⟨a, d, X 0 1, ?_, by omega, by omega, by simpa [ha, hd, w754179] using hc⟩
    rw [← ha, ← hd, ← w754179]
    exact Matrix.eta_fin_two X
  have hmem : ∀ X ∈ s, (24 * w335448 c ψ X).toNat ≠ 0 →
      ι X ∈ (w418389 p m₀).filter (w545077 τ₁ τ₂) ∧
        (24 * w335448 c ψ X).toNat = w826277 c ψ (ι X) := fun X hX h0 => by
    obtain ⟨a, d, y, rfl, ha, hd, hc⟩ := key X hX
    have w559358 : ι !![(a : ℤ), y; 0, d] = (a, d, (y : ZMod p)) := by simp [hι]
    have hL : c ψ (-(!![(a : ℤ), y; 0, d]).det) ((!![(a : ℤ), y; 0, d]).map ((↑) : ℤ → ZMod p)) =
        w205162 c ψ a y d := by
      rw [w205162, Matrix.det_fin_two_of, mul_zero, sub_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w805648]
    rw [w559358]
    unfold w335448 at h0 ⊢
    split_ifs at h0 ⊢ with hm
    · simp at h0
    rw [hL] at h0 ⊢
    obtain ⟨h1, h2⟩ := (w910302 H hψ ha hd y).2 fun h => by simp [h] at h0
    refine ⟨Finset.mem_filter.mpr ⟨by simp [w418389, *], y, rfl, hc, ?_⟩, rfl⟩
    rintro ⟨⟨w437290, ⟨k, hk⟩, -⟩, u, hu⟩
    dsimp only at w437290 hk hu
    refine hm ⟨k, ⟨!![1, u; 0, 1], by simp⟩, ?_⟩
    rw [← w437290, hu, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun X hX =>
    (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).2, ← Finset.sum_image]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).1
  · intro X hX X' hX' h
    obtain ⟨a, d, y, rfl, -, -, hc⟩ := key X (Finset.mem_filter.mp hX).1
    obtain ⟨a', d', y', rfl, -, -, hc'⟩ := key X' (Finset.mem_filter.mp hX').1
    simp only [hι, Prod.mk.injEq] at h
    obtain rfl : a = a' := by simpa using h.1
    obtain rfl : d = d' := by simpa using h.2.1
    rw [Int.cast_injective (α := ℂ) (add_left_cancel (hc.trans hc'.symm))]

theorem w699184.w881962 (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, w891620 X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := w012672 h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (w908788 H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

private theorem w300458 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.w231743 t) {M : ℕ}
    {u v Y : ℝ} (hu : 0 < u) (hY : ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → (τ₂ : ℂ) = u * τ₁ + v →
      (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂)
    {τ₁ τ₂ : ℍ} (hτ : (τ₂ : ℂ) = u * τ₁ + v) :
    (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  simp only [fun τ₁ (τ₂ : ℍ) => natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := M)
    (h.w623620 hψ τ₁ _ τ₂.im_pos)] at hY ⊢
  intro k hk
  set Φ : ℂ → ℂ := fun w => ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i (ofComplex w)) *
    iteratedDeriv k (fun z => b i' (ofComplex z)) (u * w + v) with hΦ
  have hD : ∀ τ₁ τ₂ : ℍ, (τ₂ : ℂ) = u * τ₁ + v →
      iteratedDeriv k (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ = Φ τ₁ := fun τ₁ τ₂ hτ => by
    simp only [h.w150139 hψ, hΦ, ← hτ, ofComplex_apply]
    rw [iteratedDeriv_fun_sum fun i _ =>
      (analyticAt_const.fun_mul (h.w796720 i _ τ₂.im_pos)).contDiffAt]
    simp only [iteratedDeriv_const_mul_field]
  have w588651 : ∀ w : ℂ, 0 < w.im → 0 < ((u : ℂ) * w + v).im := fun w hw => by
    simpa using mul_pos hu hw
  have hA : AnalyticOnNhd ℂ Φ {z | 0 < z.im} := fun w hw => by
    have hL : AnalyticAt ℂ (fun w : ℂ => (u : ℂ) * w + v) w := by fun_prop
    simp only [hΦ, iteratedDeriv_eq_iterate]
    exact Finset.analyticAt_fun_sum _ fun i' _ => (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (h.w796720 i w hw)).mul
        (((h.w796720 i').iterated_deriv k _ (w588651 w hw)).comp_of_eq hL rfl)
  have w597482 : max Y 0 < (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I).im := by simp
  have w000881 : Φ =ᶠ[𝓝 (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds w597482)] with w hw
    have hw0 : 0 < w.im := (le_max_right _ _).trans_lt hw
    exact (hD ⟨w, hw0⟩ ⟨_, w588651 w hw0⟩ rfl).symm.trans
      (hY ⟨w, hw0⟩ ⟨_, w588651 w hw0⟩ ((le_max_left _ _).trans_lt hw) rfl k hk)
  exact (hD τ₁ τ₂ hτ).trans (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected ((le_max_right _ _).trans_lt w597482) w000881 τ₁.im_pos)

private theorem w360198 (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h₀ : X₀ 1 0 = 0) {D : ℤ} (hD : D ≠ 0)
    (hs : ∀ X ∈ s, 0 < X.det ∧ 0 < X 0 0 ∧ ∃ k : ℤ, D • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : w891620 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨w557112, hτ⟩ := hτ
  rw [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at w557112
  have hd : (X₀ 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul w557112.ne'
  have hu : (0 : ℝ) < X₀ 0 0 / X₀ 1 1 := div_pos_iff.mpr (by exact_mod_cast mul_pos_iff.mp w557112)
  obtain ⟨Y, hY⟩ := h.w881962 H hψ
  refine w300458 h hψ (v := X₀ 0 1 / X₀ 1 1) (Y := max Y (Y / (X₀ 0 0 / X₀ 1 1))) hu
    (fun σ₁ σ₂ h₁ hσ => hY σ₁ σ₂ ((le_max_left _ _).trans_lt h₁) ?_ s fun X hX => ?_) ?_
  · have := (div_lt_iff₀' hu).mp ((le_max_right _ _).trans_lt h₁)
    rw [← coe_im σ₂, hσ]
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, coe_im]
  · obtain ⟨h1, h2, k, hk⟩ := hs X hX
    have e := fun i j => congrFun (congrFun hk i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    have w754179 : X 1 0 = 0 := by simpa [h₀, hD] using e 1 0
    refine ⟨⟨h1, mul_left_cancel₀ (Int.cast_ne_zero (α := ℂ).mpr hD) ?_⟩, w754179, h2⟩
    have e' := fun i j => congrArg (Int.cast : ℤ → ℂ) (e i j)
    push_cast at e' hσ
    field_simp at hσ
    rw [w754179, Int.cast_zero]
    linear_combination σ₁ * e' 0 0 + e' 0 1 - σ₂ * e' 1 1 - k * hσ
  · rw [h₀] at hτ
    push_cast at hτ ⊢
    field_simp
    linear_combination -hτ

private theorem w049613 (hF : w286646) (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (g : SL(2, ℤ)) {X Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : Z = g.1 * X ∨ Z = -(g.1 * X)) :
    w335448 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) Z = w335448 c ψ X := by
  classical
  have hneg : ∀ X, w335448 c ψ (-X) = w335448 c ψ X := fun X => by
    unfold w335448
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h, neg_neg]⟩
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h]⟩
    · rw [Matrix.map_neg _ Int.cast_neg, H.v872794 hF hψ, Matrix.det_neg]
      simp
  have hmul : ∀ X, w335448 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g.1 * X) =
      w335448 c ψ X := fun X => by
    unfold w335448
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      refine ⟨k, g⁻¹ * u, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_smul, ← h, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, g * u, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul]⟩
    · have := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
        (-X.det) (X.map (↑))
      rw [Matrix.det_mul, g.2, one_mul, ← this,
        show (g.1 * X).map ((↑) : ℤ → ZMod p) = _ from Matrix.map_mul (f := Int.castRingHom _)]
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, v167553.v642313]
      rfl
  rcases w512847 with rfl | rfl
  · exact hmul X
  · rw [← Matrix.mul_neg, hmul, hneg]

private theorem w194664 (hF : w286646) (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ X ∈ s, 0 < X.det ∧ -X ∉ s ∧ ∃ k : ℤ, X₀.det • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : w891620 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), (g.1 * X₀) 1 0 = 0 := by
    obtain ⟨a, d, ha, hd, hu⟩ := extract_gcd (X₀ 0 0) (X₀ 1 0)
    obtain ⟨u, v, huv⟩ := (gcd_isUnit_iff a d).mp hu
    refine ⟨⟨!![u, v; -d, a], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination a * hd - d * ha
  have w387345 : ∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := fun τ => by
    rw [coe_specialLinearGroup_apply]
    simp
  have hden : (g 1 0 : ℂ) * τ₂ + g 1 1 ≠ 0 := fun h0 => (g • τ₂).ne_zero (by rw [w387345, h0, div_zero])
  have w557112 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, (g.1 * X).det = X.det := fun X => by
    rw [Matrix.det_mul, g.2, one_mul]
  have hψ' := hψ.left (w610626 g)
  set ν : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X =>
    if 0 < (g.1 * X) 0 0 then g.1 * X else -(g.1 * X) with hν
  have w103719 : ∀ X, ν X = g.1 * X ∨ ν X = -(g.1 * X) := fun X => ite_eq_or_eq _ _ _
  have hinj : Set.InjOn ν s := fun X hX X' hX' w477127 => by
    have hc : ∀ {X X'}, g.1 * X = g.1 * X' → X = X' := fun {X X'} h => by
      simpa [← Matrix.mul_assoc, Matrix.adjugate_mul] using congrArg ((g⁻¹).1 * ·) h
    rcases w103719 X with h1 | h1 <;> rcases w103719 X' with h2 | h2 <;> rw [h1, h2] at w477127
    · exact hc w477127
    · exact absurd (hc (w477127.trans (Matrix.mul_neg _ _).symm) ▸ hX) (hs X' hX').2.1
    · exact absurd (hc (w477127.symm.trans (Matrix.mul_neg _ _).symm) ▸ hX') (hs X hX).2.1
    · exact hc (neg_injective w477127)
  have key := w360198 h H hψ' (s := s.image ν) hg hτ.1.ne' (τ₁ := τ₁) (τ₂ := g • τ₂)
    (fun Z w512847 => ?_) ⟨w557112 X₀ ▸ hτ.1, ?_⟩
  · rw [Finset.sum_image hinj] at key
    simp only [fun X => w049613 hF H hψ g (w103719 X)] at key
    set μ : ℂ → ℂ := fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)
    have hμ : AnalyticAt ℂ μ τ₂ := AnalyticAt.div (by fun_prop) (by fun_prop) hden
    have w000881 : (fun z : ℂ => R ψ τ₁ (ofComplex z)) =ᶠ[𝓝 (τ₂ : ℂ)]
        (fun z : ℂ => R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (ofComplex z)) ∘ μ := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, show μ z = _ from (w387345 ⟨z, hz⟩).symm,
        ofComplex_apply, (h.w163620 ψ 1 g τ₁ _ hψ).1]
    have hA := h.w623620 hψ' τ₁ _ (g • τ₂).im_pos
    rw [w387345] at key hA
    rw [analyticOrderAt_congr w000881, AnalyticAt.analyticOrderAt_comp (g := μ) hA hμ]
    exact key.trans (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      ((hμ.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _))))
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp w512847
    obtain ⟨h1, -, k, hk⟩ := hs X hX
    have hk' : X₀.det • (g.1 * X) = k • (g.1 * X₀) := by
      rw [← Matrix.mul_smul, hk, Matrix.mul_smul]
    have w754179 : (g.1 * X) 1 0 = 0 := by
      simpa [hg, hτ.1.ne'] using congrFun (congrFun hk' 1) 0
    have w783849 : (g.1 * X) 0 0 ≠ 0 := fun h0 => by
      rw [← w557112, Matrix.det_fin_two, h0, w754179] at h1
      simp at h1
    simp only [hν]
    split_ifs with h0
    · exact ⟨w557112 X ▸ h1, h0, k, hk'⟩
    · refine ⟨by rw [Matrix.det_neg, w557112]; simpa, ?_, -k, by rw [smul_neg, _root_.neg_smul, hk']⟩
      rw [Matrix.neg_apply]
      omega
  · rw [w387345]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) * hτ.2

theorem w699184.w491430 (hF : w286646)
    (h : w699184 c m₀ N₀ t A r b β n m R) (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, w891620 X τ₁ τ₂ ∧ -X ∉ s) :
    (((24 * ∑ X ∈ s, w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  classical
  have hle : (24 * ∑ X ∈ s, w335448 c ψ X).toNat ≤
      ∑ X ∈ s, (24 * w335448 c ψ X).toNat := by
    rw [Int.toNat_le, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun X _ => Int.self_le_toNat _
  refine (Nat.cast_le.mpr hle).trans ?_
  set g : Matrix (Fin 2) (Fin 2) ℤ → ℂ → ℂ := fun X w => (X 0 0 * w + X 0 1) / (X 1 0 * w + X 1 1)
  have hden : ∀ X ∈ s, (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun X hX h0 => by
    have w754179 : X 1 0 = 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h0
    have w206190 : X 1 1 = 0 := by simpa [w754179] using h0
    simpa [Matrix.det_fin_two, w754179, w206190] using (hs X hX).1.1
  have hg : ∀ X ∈ s, Tendsto (g X) (𝓝[≠] τ₁) (𝓝 τ₂) := fun X hX => by
    rw [show (τ₂ : ℂ) = g X τ₁ from eq_div_of_mul_eq (hden X hX) (by rw [(hs X hX).1.2, mul_comm])]
    exact (ContinuousAt.div (f := fun w : ℂ => X 0 0 * w + X 0 1)
      (g := fun w : ℂ => X 1 0 * w + X 1 1) (by fun_prop) (by fun_prop)
      (hden X hX)).tendsto.mono_left nhdsWithin_le_nhds
  have hU : ∀ τ : ℍ, ∀ᶠ w in 𝓝 (τ : ℂ), 0 < w.im := fun τ =>
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hc : ∀ z : ℂ, 0 < z.im → ContinuousAt
      (fun x : ℂ × ℂ => R ψ (ofComplex x.1) (ofComplex x.2)) ((τ₁ : ℂ), z) := fun z hz => by
    simp only [h.w150139 hψ]
    exact tendsto_finsetSum _ fun i' _ => (tendsto_finsetSum _ fun i _ =>
      ((h.w796720 i _ τ₁.im_pos).continuousAt.tendsto.comp
        (continuous_fst.tendsto ((τ₁ : ℂ), z))).const_mul _).mul
      ((h.w796720 i' _ hz).continuousAt.tendsto.comp
        (continuous_snd.tendsto ((τ₁ : ℂ), z)))
  refine w575177 (l := 𝓝[≠] (τ₁ : ℂ)) s g _ isOpen_upperHalfPlaneSet τ₂.im_pos
    (f := fun w z => R ψ (ofComplex w) (ofComplex z))
    (fun w => (h.w623620 hψ _).differentiableOn)
    (h.w623620 hψ _ _ τ₂.im_pos) (fun z hz => ?_) (K := ‖R ψ τ₁ τ₂‖ + 1) ?_ hg ?_
  · simpa [Function.comp_def] using ((hc z hz).tendsto.comp
      ((Continuous.prodMk_left z).tendsto _)).mono_left nhdsWithin_le_nhds
  · refine (prod_mono_left _ nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact (hc _ τ₂.im_pos).norm.eventually (ge_mem_nhds (by simp))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU τ₁),
      (eventually_all_finset s).mpr fun X hX => (hg X hX).eventually (hU τ₂),
      (eventually_all_finset s).mpr fun X hX => nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun w : ℂ => (X 1 0 : ℂ) * w + X 1 1) (by fun_prop) (hden X hX))]
      with w w713276 hw hz hd X₀ w640087
    have w120650 : ∀ X ∈ s, g X w = g X₀ w → w891620 X ⟨w, hw⟩ ⟨_, hz X₀ w640087⟩ := fun X hX w244328 =>
      ⟨(hs X hX).1.1, by rw [coe_mk, coe_mk, ← w244328, mul_div_cancel₀ _ (hd X hX)]⟩
    rw [ofComplex_apply_of_im_pos hw]
    refine w194664 hF h H hψ (fun X hX => ?_) (w120650 X₀ w640087 rfl)
    obtain ⟨hX, w244328⟩ := Finset.mem_filter.mp hX
    exact ⟨(hs X hX).1.1, fun h => (hs X hX).2 (Finset.mem_of_mem_filter _ h),
      w676280 (hs X hX).1 (hs X₀ w640087).1 (w120650 X hX w244328) (w120650 X₀ w640087 rfl) w713276⟩

end w461327.E
