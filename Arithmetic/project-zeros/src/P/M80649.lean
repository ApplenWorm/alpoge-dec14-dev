module

public import P.M80458
public import P.M69489
public import P.M31659
public import P.M69626
public import P.M86660
public import P.M21962
public import P.M26091
public import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w192360
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w990789 (E : w541013 L) {m q : ℕ} {a : w354910 L} (h : E.w323743 m a q) :
    w733139 E.w E.sc E.w229224 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩

theorem w832255 (E : w541013 L) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q}
    (h : E.w323743 m a q) (hX : w369767 X) : (E.ℛ.w293067 a q X, E.ℛ.w293067 a q X) ∈ w156205 E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem w923304 (E : w541013 L) (g : w354531 v642603) (y u : E.w.W.M.F) (h : (y, u) ∈ w156205 E.ℛ E.g) :
    (g • y, g • u) ∈ w156205 E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.w293067 a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.w293067 a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', w205776 g X, h1, h2, ha, ha', hadm, hX.w205776 g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.w654594, E.w989337, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.w654594, E.w989337, ha'⟩ hadm g X hX]

theorem v815277 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q) {Γ : Type} [Fintype Γ] (T' : w131897 → Γ)
      (z v : E.w.W.M.F), E.w323743 m a q → w369767 (fun ω => (X ω, T' ω)) → v050344 T' z → v050344 T' v → E.v970510 z →
      E.v970510 v → w530770 (E.S.v040221 (E.ℛ.w293067 a q X ⊞₂ z)) (E.S.v040221 v) ≤ w530770 (E.S.v040221 z) (E.S.v040221 v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v w604799 hU hz w573381 hzt hvt => ?_⟩
  obtain ⟨-, w236722, w056674⟩ := hE
  have hX : w369767 X := (show w369767 (v908891 X T') from hU).v206528
  have hfix : v050344 X (E.ℛ.w293067 a q X) := E.ℛ.fix X (w990789 E w604799) w604799.2.2.2.2 hX
  have hap : w355524 E.w.toExt {E.ℛ.w293067 a q X} {z, v} := by
    refine w920300.w379801.w640158 (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact w573381
  have w137697 := E.indep.strip _ _ (w832255 E w604799 hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w806963 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have w730784 : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have w857782 : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact w236722
  have w902941 : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have w735590 : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    w056674.trans (inv_anti₀ w735590 (le_self_pow₀ w902941 (by omega)))
  have w172530 : E.sc.T ≠ 0 := w735590.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have w110434 : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) w806963.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ w806963 w110434
  linarith

theorem w235487 (k κ : ℕ) {Z s γ : ℝ} (w512847 : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (w528902 : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have w081952 : (1 : ℝ) ≤ Z := by linarith
  have w019127 : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ w081952
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ w081952
  have w671926 : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ w081952)
  have w862527 : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have w182151 : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right w182151 (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := w862527
  have w919336 : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ w081952 (by norm_num)
    nlinarith
  have w476649 : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) w019127.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right w919336 w476649
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := w862527
  have w347781 : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le w081952 hB1
  have w141358 : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left w347781 (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [w902749]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← w902749] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have w595136 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have w892869 : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) w892869 (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left w081952 (show 0 ≤ M * B by nlinarith)]
    linarith
  · have w708310 : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg w671926.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos w671926 (by positivity)) w708310
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left w708310 hinv
    have w846707 : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM w846707.le, mul_le_mul_of_nonneg_right hM1 w846707.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have w762611 : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) w846707.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt w762611
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have w560937 : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := w560937
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem w339574 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q) {Γ : Type} [Fintype Γ] (T' : w131897 → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.w323743 m a q → w369767 (fun ω => (X ω, T' ω)) → v050344 T' z → v050344 T' v →
      z.v463997 = 0 → w225675 z ≤ E.Z ^ κ → w682062 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      w530770 (E.S.v040221 (E.ℛ.w293067 a q X ⊞₂ z)) v ≤ w530770 (E.S.v040221 z) v + w225675 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := w170708 (L := L)
  obtain ⟨c₂, hc₂⟩ := w920300.w541013.w776504 (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v w604799 hU hz w573381 w333658 w815141 w484762 => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  have w463963 : E.v364617 c₂ := hE.mono (by omega)
  obtain ⟨-, w236722, w056674⟩ := hE
  have hX : w369767 X := (show w369767 (v908891 X T') from hU).v206528
  have w630299 := w990789 E w604799
  have hfix : v050344 X (E.ℛ.w293067 a q X) := E.ℛ.fix X w630299 w604799.2.2.2.2 hX
  have w328037 : w521195 (E.ℛ.w293067 a q X) := E.ℛ.w252960 X w630299 w604799.2.2.2.2 hX
  have w163894 := hc₁ E w371426 m q a X w604799 hX
  have w989767 := hc₂ E w463963 m q a X w604799 hX
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w083915 : 0 ≤ w225675 (E.ℛ.w293067 a q X) := dist_nonneg
  have hny : w225675 (E.ℛ.w293067 a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ w081952 (by omega)).trans w236722
  have w857782 : 1 ≤ E.sc.T := (one_le_pow₀ w081952).trans hT
  have w735590 : 0 < E.sc.T := by linarith
  have w172530 : E.sc.T ≠ 0 := w735590.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt w735590.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact w056674.trans (inv_anti₀ w735590 (le_self_pow₀ w857782 (by omega)))
  obtain ⟨N, hN1, w080981, w287166, w066384, w032394⟩ := w235487 k κ w512847 hs E.w104467.le hγ
  rw [hss] at w080981 w032394
  have w595136 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at w032394
  have w863424 : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 w735590.le)
  have w950555 : 0 ≤ γ' := by rw [hγ']; linarith [E.w104467]
  have hS' : Indep E.S (w156205 E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    w920300.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) w595136) w735590)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.w104467]
  have w942014 : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) w595136)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have w464011 : w682062 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.w293067 a q X) := by
    obtain ⟨y', h1, h2⟩ := w163894
    refine ⟨y', h1.mono ?_, h2.trans (w942014.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have w045176 : w682062 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := w484762
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) w066384), h2.trans ho⟩
  have w611030 : 2 * (N : ℝ) * (w225675 (E.ℛ.w293067 a q X) + w225675 z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (w225675 (E.ℛ.w293067 a q X) + w225675 z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have w137697 := w920300.w379801.w248824 E.S hS' (w923304 E) (w832255 E w604799 hX) w328037
    (T := X) (T' := T') hU hfix hz w333658 v w573381 N hN1 w950555 w611030 w464011 w045176
  have w961853 : 0 ≤ w225675 v := dist_nonneg
  have w415551 : w225675 (E.ℛ.w293067 a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have w476890 : w225675 (E.ℛ.w293067 a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left w476890 w961853]

end w920300.w192360

end

