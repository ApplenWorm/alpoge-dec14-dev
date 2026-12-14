import P.M37447
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w217210 (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def w687699 (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem w594986 (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : w687699 N X i j = X i j := rfl
theorem w851513 (N : ℕ) (X : Matrix ι ι ℤ) : w687699 N Xᵀ = (w687699 N X)ᵀ := rfl
theorem w105036 (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : w687699 N (n • X) = (n : ZMod N) • w687699 N X := by
  ext i j; rw [w594986, Matrix.smul_apply, Matrix.smul_apply, w594986]; simp
theorem w545402 {N : ℕ} {A B : Matrix ι ι ℤ} : w217210 N A B ↔ w687699 N A = w687699 N B := by
  simp only [w217210, ← Matrix.ext_iff, w594986, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem w217210.v873494 {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : w217210 N' A B) (hd : N ∣ N') : w217210 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem w217210.v821038 {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : w217210 N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ w091238 ι) : ∃ v ∈ w091238 ι, w871141 A *ᵥ y = w871141 B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.v873494 hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, w866382 (Matrix.of K) hy, ?_⟩
  rw [this, map_add, w946478, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem w217210.w507286 {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : w217210 N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ w091238 ι) : ∃ v ∈ w091238 ι, w871141 A *ᵥ y = w871141 B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.v821038 (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem w037051 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem w899560 {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → w217210 N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (w037051 fun N hN => h N hN i j)

theorem w405044 (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← w228187]; congr 1; ring⟩
theorem w137244 {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [w228187, w228187, map_zpow₀, h]
theorem w873483 {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := w623490 h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure w568688 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  w555095 : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ w217210 N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ w091238 ι →
    σ (Θ y) = κ * w223361 (w871141 (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem w568688.v308409 (h : w568688 Ω σ Θ w223361 u) (D : w194980 Ω χ' J' w223361) :
    ∃ w, w568688 Ω σ.symm w223361 Θ w ∧ ∀ N, 0 < N → w687699 N (w N) * w687699 N (u N) = 1 ∧ w687699 N (u N) * w687699 N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → w687699 N w * w687699 N (u N) = 1 ∧ w687699 N (u N) * w687699 N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ w217210 N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := w405044 σ.symm hN
    have w058584 : (k' : ZMod N) * k = 1 := by
      have := w137244 hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := w873483 hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [w545402, map_mul, map_mul, w851513, w105036] at hu
    have w976298 : w687699 N Ω * w687699 N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : w687699 N ((-k') • (Ω * ((u N)ᵀ * Ω))) * w687699 N (u N) = 1 := by
      rw [w105036, map_mul, map_mul, w851513, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, w976298, smul_smul]
      simp [w058584]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [w545402, map_mul, map_mul, w851513, w105036 N k']
    generalize w687699 N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * w687699 N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • w687699 N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, w058584, one_smul]
      _ = (k' : ZMod N) • ((w687699 N (u N) * W)ᵀ * w687699 N Ω * (w687699 N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, w573381⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : w217210 N' (u N' * w N') 1 := w545402.2 (by simpa using (hw N' hN').2.1)
    have h2 := w545402.1 (h1.v873494 hd)
    rw [map_mul, map_one, ← w545402.1 (h.w555095 N N' hN' hd)] at h2
    rw [w545402, ← mul_one (w687699 N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : w217210 N' (u N' * w N') 1 := w545402.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.w507286 hd hy
    have := w573381 N N' hN' hd _ (w866382 (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.w443008 hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem w568688.w661164 (h : w568688 Ω σ Θ w223361 u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ w091238 ι) (hy : (N : ℂ) • y ∈ w091238 ι) :
    σ (ex (-v407895 Ω x y / 2)) = ex (-v407895 Ω (w871141 (u N') *ᵥ x) (w871141 (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, w573381, e⟩ := hu.w507286 hd hy
  obtain ⟨n, hn⟩ := w351397 Ω hx hy
  obtain ⟨n', hn'⟩ := w351397 1 hx w573381
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [w201544, w163786] at hn
  have h1 : -v407895 Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, w137244 hk, w550969, ← w425287, ← map_mul, ← map_mul, e, w946478, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine w001669 n' ?_
  simp only [v407895, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def v667774 (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ v549765 Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ w091238 ι →
    σ (f y) = f' (w871141 (u N') *ᵥ y) ∧ ∀ v ∈ w091238 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem w568688.w915762 (h : w568688 Ω σ Θ w223361 u) (D : w194980 Ω χ' J' w223361) {x : ι → ℂ} (hx : w276576 x) :
    v667774 Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, w573381⟩ := h.val
  have hx' := w866382 (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (w871141 (u (2 * d ^ 2)) *ᵥ x) w223361, Submodule.smul_mem _ _ (w993605 D.form D.w499379 _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v w573381 => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.w555095 _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).w507286 dvd_rfl hx
    obtain ⟨n, hn⟩ := w351397 Ω hv' (w866382 (u N') hx)
    rw [v043278, map_mul, h.w661164 h2 h3 (w449390 h1 hx) hy,
      w573381 N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (w449390 h1 hx)), Pi.smul_apply, v043278, e, ← add_assoc,
      mul_smul, D.w663959 (w841239 d hv'), ← mul_assoc (ex _) (ex _), ← w958366, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (w001669 n ?_).symm
    simp only [w537553, w830697, w201544, w163786] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := w351397 Ω (w449390 h1 hx') w573381
    rw [Pi.smul_apply, Pi.smul_apply, v043278, v043278, add_right_comm,
      D.w443008 (by rw [smul_add]; exact add_mem hy (w449390 h1 hx')) w573381]
    congr 2
    refine (w001669 n ?_).symm
    simp only [w830697, w201544, w163786] at hn ⊢
    linear_combination hn
theorem w770267 {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, v667774 Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : v667774 Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v w573381 => by simp only [Pi.add_apply, q v w573381, q' v w573381]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v w573381 => by simp only [Pi.smul_apply, q v w573381]⟩

def w265480 (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - w871141 (b N) *ᵥ t ∈ w091238 ι
theorem w265480.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : w265480 b s s') (h' : w265480 b t t') :
    w265480 b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem w401206 (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem w194980.v046139 (D : w194980 Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217210 N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', w276576 t → w276576 t' → w265480 b t t' → ‖Θ t'‖ = G t)
    (w069986 : ∀ t', w276576 t' → ∃ t, w276576 t ∧ w265480 b t t') : ∃ B, ∀ N, 0 < N → w217210 N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have w271105 : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • w684624 (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • w684624 (Pi.single j (s K))
    have hpq : ∀ K, w276576 (p K) := fun K => (w750747 (w854902 _)).v964276 (hN K)
    have w710418 : ∀ K, w276576 (t K) := fun K => (w750747 (w854902 _)).v964276 (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, w252276, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (w271105 K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (w271105 K)]; linarith
    have hgr : ∀ K, w265480 b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, w573381, e⟩ := (w555095 _ _ hN' hd).v821038 (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact w854902 _)
      choose k hk using hz K
      have : p K - w871141 (b (N K)) *ᵥ t K = w684624 k := by
        simp only [p, t]
        rw [mulVec_smul, w313727, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← w959317]
        congr 1; ext i; simpa using hk i
      convert add_mem (w854902 k) w573381 using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (w271105 K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, w252276, div_eq_inv_mul] using h2
      · simp [t, w252276, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have w423175 : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : w492462 q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).v153280 i).symm)
    have w190203 : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.w014148 hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := w069986 y hy
        have h1 := ((D.w499379.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (w710418 _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [w190203, norm_zero] at w423175; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => w401206 (b (N * (K + 1)) i j) hN'
    have : ∀ s : ℕ, s ≤ N → ∀ i, 4 * (|r i| * s) < (N * (K + 1) : ℕ) := fun s => by
      induction s with
      | zero => intro _ i; simpa using hN
      | succ s ih =>
        intro hs i
        have := A _ (s + 1) (fun i => r i * (s + 1 : ℕ)) hN' (Nat.mul_le_mul_right _ hs)
          (fun i => by rw [← sub_mul]; exact (hr i).mul_right _) (fun i => by
            have h1 := ih (by omega) i
            have h2 := hr' i
            have h3 := abs_nonneg (r i)
            rw [abs_mul, Nat.abs_cast, Nat.cast_succ s]
            rcases s.eq_zero_or_pos with rfl | h
            · simpa using h2
            · have : (1 : ℤ) ≤ s := by exact_mod_cast h
              nlinarith) i
        rwa [abs_mul, Nat.abs_cast] at this
    have h1 := this N le_rfl i
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    have h2 : |r i| ≤ K := by
      push_cast at h1
      by_contra! h
      nlinarith [abs_nonneg (r i)]
    refine ⟨r i, Finset.mem_Icc.2 (abs_le.1 h2), ?_⟩
    have h3 := w555095 N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (w555095 _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end w810138.w994896
