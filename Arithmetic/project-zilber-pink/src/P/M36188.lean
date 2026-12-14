import P.M40516
import P.M02927

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w208456

open Filter Topology

noncomputable section

def w427383 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def v758983 {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem w368042 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : v758983 s (w427383 s u) = w580284 s u := by
  funext i
  simp only [v758983, w427383, w580284]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def w903322 {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := v758983 s
  map_add' a b := by
    funext i
    simp only [v758983, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [v758983, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def w871531 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (v758983 s w.2.2))

theorem w680747 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (w871531 s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ w903322 s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : w871531 s A φ = φ ∘ ⇑L := by
    funext w
    simp [w871531, L, w903322]
  rw [h3]
  exact h2.comp h1

def w785948 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, w427383 s (A w.2.2))

theorem w851581 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (w785948 (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have w573381 : Continuous (fun u : Fin N → ℂ => w427383 s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (w573381.comp (hA.comp continuous_snd.snd)))

theorem w939240 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    w785948 (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [w785948, w427383]

def w389865 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem w577409 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (w389865 (r := r) (p := p) J β) 0 := by
  unfold w389865
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem w877960 {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def w720778 (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem w428330 (k D : ℕ) : (w720778 k D).card = (D + 1) ^ k := by
  simp [w720778, Fintype.card_piFinset]

theorem w172375 {k D : ℕ} {β : Fin k → ℕ} : β ∈ w720778 k D ↔ ∀ i, β i ≤ D := by
  simp [w720778, Fintype.mem_piFinset]

def w022117 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ w720778 k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem w652918 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (w022117 k D T ω) =
      ∑ β ∈ w720778 k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [w022117, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem w206891 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ w720778 k D, ω β ≠ 0) : w022117 k D T ω ≠ 0 := by
  classical
  obtain ⟨w564077, w814361, w713276⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm w564077)) h0
  rw [MvPolynomial.coeff_zero, w022117, MvPolynomial.coeff_sum, Finset.sum_eq_single w564077] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω w564077 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, w564077 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast w713276) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd w814361 h

theorem w675599 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (w022117 k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := w172375.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem w100532 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (w022117 k D T ω) = ((∑ β ∈ w720778 k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [w652918]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem w154736 (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem w301961 (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have w360354 : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have w143865 : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) w143865
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) w143865
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem w326945 {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (w214664 X w296332 e ε0 : ℝ) (w737117 : Γ → ℂ) (w165243 : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (w039027 : 0 < w214664) (hX : 0 ≤ X) (w624850 : 0 ≤ w296332) (he : 0 ≤ e)
    (w551961 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ w214664) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖w737117 γ‖ ≤ w296332) (w710571 : ∀ α, ‖w165243 α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * w165243 α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / w214664 : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * w737117 γ‖ ≤
      w214664 * (Fintype.card Γ * Fintype.card K * (w296332 * ε0)) +
        B.card * (X * w214664 * (Fintype.card Γ * (e * w296332))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, w737117 γ * w165243 α *
      ((w214664 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / w214664 : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * w165243 α) * w737117 γ := ⟨_, rfl⟩
  have w133331 : (w214664 : ℂ) ≠ 0 := by exact_mod_cast w039027.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * w165243 α * w737117 γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * w165243 α * w737117 γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * w165243 α * w737117 γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * w737117 γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * w165243 α * w737117 γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * w165243 α) * w737117 γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ w214664 * (Fintype.card Γ * Fintype.card K * (w296332 * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, w737117 γ * w165243 α *
          ((w214664 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / w214664 : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ w472892 : Γ, ∑ _α : K, w296332 * (w214664 * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w039027]
          have h1 : ‖w737117 γ‖ * ‖w165243 α‖ ≤ w296332 := by
            calc ‖w737117 γ‖ * ‖w165243 α‖ ≤ w296332 * 1 := mul_le_mul (hM γ) (w710571 α) (norm_nonneg _) w624850
              _ = w296332 := mul_one _
          have h2 : w214664 * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / w214664 : ℝ) : ℂ) * ch β γ α)‖ ≤ w214664 * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) w039027.le
          exact mul_le_mul h1 h2 (by positivity) w624850
      _ = w214664 * (Fintype.card Γ * Fintype.card K * (w296332 * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * w214664 * (Fintype.card Γ * (e * w296332))) := by
    rw [hR]
    have w220495 : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * w165243 α) * w737117 γ‖ ≤ X * w214664 * (Fintype.card Γ * (e * w296332)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (w551961 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * w165243 α) * w737117 γ‖ ≤ Fintype.card Γ * (e * w296332) := by
        calc _ ≤ ∑ w472892 : Γ, e * w296332 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * w296332) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * w214664 := mul_le_mul (hω β hβ) (hτ β hβ) (w551961 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX w039027.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * w165243 α) * w737117 γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * w214664 * (Fintype.card Γ * (e * w296332)) := Finset.sum_le_sum w220495
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem w574223 (hF : w805531) : v972529 := by
  intro w634621 N ℓ s k T hT S π A P w694619 w325102 hk hsk J w827301 hInt
  obtain ⟨-, -, w277332, -⟩ := w634621
  obtain ⟨η, hη, w242119⟩ := w694619
  obtain ⟨hsN, w223311, w022437⟩ := w325102
  have w670215 : w398255 A P := ⟨hsN, fun j => ⟨(w022437 j).1, (w022437 j).2.1, (w022437 j).2.2.1⟩⟩
  obtain ⟨n, M, hM, w477261⟩ := hF π.r π.p N s A P w670215
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := w301961 k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have w294398 : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have w497956 : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH w214820 using fun β : Fin k → ℕ =>
    w477261 (w389865 (r := π.r) (p := π.p) J β) (w577409 J β)
  choose C c w970366 hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    w277332 (Fin π.r) (Fin π.p) (Fin (N - s)) (w871531 s A (φ β γ)) (w680747 s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ w720778 k D,
      w389865 J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => w214820 β
  have w694113 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ w720778 k D, ∀ γ,
      φ β γ w = w871531 s A (φ β γ) (w785948 s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [w871531, w785948, w368042]
  have w033666 := (Filter.eventually_all_finset (w720778 k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((w851581 (r := π.r) (p := π.p) s A).tendsto' 0 0 (w939240 s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, w311964⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (w694113.and w033666)))
  obtain ⟨w442132, w208877⟩ : ∃ w442132 : ℝ, w442132 = ∑ β ∈ w720778 k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have w437587 : 0 ≤ w442132 := by rw [w208877]; positivity
  have w579527 : ∀ β ∈ w720778 k D, ∀ γ, |C β γ| ≤ w442132 := by
    intro β hβ γ
    rw [w208877]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ w720778 k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨w585008, w475157⟩ : ∃ w585008 : ℝ, w585008 = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have w996114 : 0 ≤ w585008 := by rw [w475157]; positivity
  have w910720 : ∀ γ, ‖M γ 0‖ + 1 ≤ w585008 := fun γ => by
    rw [w475157]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have w552858 : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨w490702, w224255⟩ : ∃ w490702 : ℕ, w490702 = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * w585008 + 2 * w490702 * w442132 + 7 := ⟨_, rfl⟩
  have w450995 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = w490702 * (c1 * (n * (w585008 * (w442132 * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have w577001 : 0 ≤ K0 := by rw [hK0]; positivity
  have w313674 : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) w947202 (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have w428883 : 0 < η * n' := mul_pos hη (by exact_mod_cast w294398)
  have w501216 : ∀ᶠ m in w947202, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have w206100 : ∀ᶠ m in w947202, ‖π.lam m‖ < ε := by
    have := π.w378891.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have w377627 : ∀ᶠ m in w947202, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (w313674 η hη)).2 _ (lt_min hε (by positivity))
  have w112009 : ∀ᶠ m in w947202, T m ^ (-(η * n')) < ε := (tendsto_order.1 (w313674 _ w428883)).2 ε hε
  have w139974 : ∀ᶠ m in w947202, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := w242119
  have w478113 : ∀ᶠ m in w947202, ∀ x ∈ S m, ‖π.v885041 m x.2‖ ≤ T m ^ (-(η * n')) := w223311 (η * n')
  have w460772 : ∀ᶠ m in w947202, ∀ x ∈ S m, w568793 T J m x := hInt
  have w508786 : ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (w022437 j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [w501216, w206100, w377627, w112009, w139974, w478113, w460772, w508786] with m h1 h2 h3 h4 h5 w911673 h7 w376869
  have w857782 : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have w404670 : 0 < T m := by linarith
  obtain ⟨w214664, w039027⟩ : ∃ w214664 : ℝ, w214664 = T m ^ (k * D) := ⟨_, rfl⟩
  have w158175 : 1 ≤ w214664 := by rw [w039027]; exact one_le_pow₀ w857782
  have hτ : ∀ β ∈ w720778 k D, T m ^ (∑ i, β i) ≤ w214664 := by
    intro β hβ
    rw [w039027]
    apply pow_le_pow_right₀ w857782
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => w172375.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact w877960 _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ w720778 k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ w442132 := fun β hβ γ α =>
    (((w311964 hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (w579527 β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, w060693⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, w162186⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / w214664 : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have w437142 : ∀ β ∈ w720778 k D, ∀ γ α, ‖ch β γ α‖ ≤ w442132 := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using w437587
  have w532044 : ∀ β ∈ w720778 k D, 0 ≤ τ β := fun β _ => by rw [w060693]; exact pow_nonneg w404670.le _
  have hτ' : ∀ β ∈ w720778 k D, τ β ≤ w214664 := fun β hβ => by rw [w060693]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ w720778 k D, ‖cf q β‖ ≤ w442132 := by
    intro q β hβ
    rw [w162186]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have w254759 : |τ β / w214664| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (w532044 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul w254759 (w437142 β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have w565181 : 0 ≤ 4 * w214664 * Q * w585008 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) w996114
  have w478797 : 0 ≤ 2 * (w490702 : ℝ) * w442132 := mul_nonneg (by positivity) w437587
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * w214664 * Q * w585008 + 2 * w490702 * w442132 + 6⌉₊ := ⟨_, rfl⟩
  have w035229 : 4 * w214664 * Q * w585008 + 2 * w490702 * w442132 + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have w032724 : (X : ℝ) < 4 * w214664 * Q * w585008 + 2 * w490702 * w442132 + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have w978978 : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have w601450 : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (w720778 k D).card = w490702 := by rw [w224255]; exact w428330 k D
  have hcard := w099071.H.w649289.w029235 X (w720778 k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) w442132 w437587 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, w601450, w224255, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, w224255]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, w839213, w581316, w049410⟩ := w099071.H.w649289.w913018 (w720778 k D) cf w442132 hcf X hX1 hcard
  refine ⟨w022117 k D (T m) ω, w206891 k D (T m) ω w404670.ne' w839213, w675599 k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := w100532 k D (T m) ω (fun i => x.1 (J i)) z hz
  have w793083 : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact w877960 _ _ _ _ h2 ((w911673 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, w217862, w350140, w722735⟩ := w311964 w793083
  have w573381 : ‖w427383 s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have w860464 : ‖w427383 s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact w860464.trans ((w552858 x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖w427383 s (A x.1)‖ ≤ 1 := by
    have w977972 : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg w404670.le _
    rw [lt_div_iff₀ (by linarith)] at w977972
    have w004267 : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact w573381.trans this
  have w107972 : MvPolynomial.eval (fun i => x.1 (J i)) (w022117 k D (T m) ω) =
      ∑ β ∈ w720778 k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [w652918]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := w217862 β hβ
    have w333658 : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [w376869 x hx j, mul_zero]
    rw [w333658, add_zero] at hs
    rw [← hs]
    simp only [w389865, w478944.arg]
    push_cast
    ring
  obtain ⟨w165243, w097564⟩ : ∃ w165243 : (Fin (N - s) → Fin n') → ℂ,
      w165243 = fun α => ∏ i, w427383 s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨w737117, w164764⟩ : ∃ w737117 : Fin n → ℂ, w737117 = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, w214522⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have w710571 : ∀ α, ‖w165243 α‖ ≤ 1 := by
    intro α
    rw [w097564]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have w975856 : ∀ γ, ‖w737117 γ‖ ≤ w585008 := fun γ => by
    rw [w164764]; exact (hMb γ).trans (w910720 γ)
  have he0 : 0 ≤ w442132 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg w437587 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg w404670.le _)) _)
      (Real.rpow_nonneg w404670.le _))
  have w316684 : ∀ β ∈ w720778 k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * w165243 α‖ ≤
      w442132 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (w722735 β hβ γ).2
    beta_reduce at hT'
    rw [← w350140 β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * w165243 α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (w785948 s A (π.arg m x)).1 *
          ∏ i, (w785948 s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, w097564]
      beta_reduce
      split_ifs <;> simp [w785948, w478944.arg]
    rw [hsum, w214522]
    beta_reduce
    refine hT'.trans ?_
    have w247376 : ‖(w785948 s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := w911673 x hx
    have w920957 : ‖(w785948 s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) w573381 n'
    have hpos : 0 ≤ ‖(w785948 s A (π.arg m x)).2.2‖ ^ n' + ‖(w785948 s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(w785948 s A (π.arg m x)).2.2‖ ^ n' + ‖(w785948 s A (π.arg m x)).2.1‖)
        ≤ w442132 * (‖(w785948 s A (π.arg m x)).2.2‖ ^ n' + ‖(w785948 s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (w579527 β hβ γ)) hpos
      _ ≤ w442132 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add w920957 w247376) w437587
  have w510444 : ∀ β ∈ w720778 k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast w581316 β
  have hL : ∀ γ α, ‖∑ β ∈ w720778 k D, (ω β : ℂ) * (((τ β / w214664 : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := w049410 (γ, α)
    rw [w162186] at h
    exact h
  have w359813 := w326945 (w720778 k D) ω τ w214664 X w585008
    (w442132 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) w737117 w165243 ch φv
    (by linarith) (Nat.cast_nonneg _) w996114 he0 w532044 hτ' w510444 w975856 w710571 w316684 hL
  have w616323 : MvPolynomial.eval (fun i => x.1 (J i)) (w022117 k D (T m) ω) =
      ∑ β ∈ w720778 k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * w737117 γ := by
    rw [w107972, w060693, w214522, w164764]
  rw [← w616323] at w359813
  have w982931 : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, w982931, hBc] at w359813
  have w437185 : (0 : ℝ) < X := by linarith
  have w669174 : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have w881154 : w214664 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (w585008 * (2 / X))) ≤ 1 / 2 := by
    rw [show w214664 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (w585008 * (2 / X))) = 2 * (w214664 * Q * w585008) / X by
      rw [w669174]; field_simp]
    rw [div_le_iff₀ w437185]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg w404670.le _
  have w533228 : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul w404670.le]
    congr 2
    ring
  have w070823 : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le w857782
      push_cast
      linarith
    rw [Real.rpow_neg w404670.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos w404670 _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have w327966 : (X : ℝ) ≤ c1 * w214664 := by
    have h7 : 2 * (w490702 : ℝ) * w442132 + 7 ≤ (2 * w490702 * w442132 + 7) * w214664 :=
      le_mul_of_one_le_right (by linarith) w158175
    have w376869 : c1 * w214664 = 4 * w214664 * Q * w585008 + (2 * w490702 * w442132 + 7) * w214664 := by rw [hc1]; ring
    linarith
  have w251543 : (w490702 : ℝ) * (X * w214664 * (n * (w442132 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * w585008)))
      < 1 / 2 := by
    rw [w533228, ← hu]
    have hy0 : 0 ≤ w214664 ^ 2 * u := by positivity
    have hyT : w214664 ^ 2 * u * T m ≤ 1 := by
      have w369358 : T m ≤ T m ^ 3 := le_self_pow₀ w857782 (by norm_num)
      calc w214664 ^ 2 * u * T m ≤ w214664 ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left w369358 hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [w039027]; ring
        _ ≤ 1 := w070823
    have w162088 : (w490702 : ℝ) * (X * w214664 * (n * (w442132 * (a ^ n' * u + u) * w585008))) ≤ K0 * (w214664 ^ 2 * u) := by
      rw [hK0]
      have w220781 : 0 ≤ (w490702 : ℝ) * (w214664 * (n * (w442132 * (a ^ n' * u + u) * w585008))) := by positivity
      calc (w490702 : ℝ) * (X * w214664 * (n * (w442132 * (a ^ n' * u + u) * w585008)))
          = (X : ℝ) * ((w490702 : ℝ) * (w214664 * (n * (w442132 * (a ^ n' * u + u) * w585008)))) := by ring
        _ ≤ (c1 * w214664) * ((w490702 : ℝ) * (w214664 * (n * (w442132 * (a ^ n' * u + u) * w585008)))) :=
          mul_le_mul_of_nonneg_right w327966 w220781
        _ = _ := by ring
    refine w162088.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (w214664 ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right w577001 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (w022117 k D (T m) ω)‖ < 1 := by
    push_cast at w359813
    refine w359813.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [w154736 _ hlt, Int.cast_zero]

end

end w211692.F.w208456
