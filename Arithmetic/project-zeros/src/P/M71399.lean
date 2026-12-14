module
public import P.M53687
public import P.M24607
public import P.M87919
public import P.M18173
public import P.M62891
public import P.M57026
public import P.M48872
public import P.M99286

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

theorem w055625 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * w249205 sc.n st - w216725 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := w153456.w471826 hS (c₁ + 1)
  obtain ⟨w010438, hB⟩ := w153456.w546903 hS (c₁ + 1)
  obtain ⟨w519884, w512847⟩ := w153456.w766324 hS c₁
  refine ⟨max cH (max w010438 w519884), ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk w602379 w198784 σ' hσ1 w733617 w253264 hΛ Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz
  have w702812 : cH ≤ c := (le_max_left _ _).trans hc
  have w536415 : w010438 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have w230147 : w519884 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases w619423 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact w512847 c w230147 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w602379 w198784 σ' hσ1 w733617 w253264
      hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz
  push_neg at w619423
  obtain ⟨B', hB'⟩ := w816737.w057984 Q Z w336062
  have w944431 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.w775467]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w907243.2.2.2.1
  have w417284 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with w726349
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w804568 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w043364 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have w453517 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have w564360 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have w354342 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have w174783 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right w174783 (by positivity)
    have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have w598298 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ w417284 (by norm_num)
    have w626430 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ w417284
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr w944431
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have w293437 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv w293437
  have w094699 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg w094699 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have w110546 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have w469865 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have w999239 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : w904492.v999155 w.A.M k :=
    { g := D.g, det := D.det, w560302 := D.w560302, z := fun u => w904492.w381057 R (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)),
      R := fun _ => R, int := fun _ => w904492.w179018 R _ }
  have h1 := hH c w702812 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w602379 w198784 σ' hσ1
    w733617 w253264 hΛ R hR1 w804568 w043364 B' Z hB' s w944985 w109850 D₁ w105040 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c w536415 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ w394628 w870383 J ν hν hk w602379 w198784 σ' hσ1 w733617 w253264 R
    hR1 w804568 w043364 B' Z hB' e₀ he₀ s w944985 w109850 D D₁ w105040 w105040 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem w534964 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = w320320 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z)) ≤ e₀ →
      k * σ' * w249205 sc.n st - w216725 e sc.n st + lo * w750798 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := w153456.w188427 hS (c₁ + 1)
  obtain ⟨w010438, hB⟩ := w153456.w399261 hS (c₁ + 1)
  obtain ⟨w519884, w512847⟩ := w153456.w167998 hS c₁
  refine ⟨max cH (max w010438 w519884), ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk w602379 w198784 σ' hσ1 w733617 w253264 hΛ Z w336062 e₀ he₀ s w944985 w109850 v w573381 w275676 w401429 D w105040 hDz w279917 w530513
  have w702812 : cH ≤ c := (le_max_left _ _).trans hc
  have w536415 : w010438 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have w230147 : w519884 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases w619423 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact w512847 c w230147 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w198784 σ' hσ1 w733617 w253264
      hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 v w573381 w275676 w401429 D w105040 hDz w279917 w530513
  push_neg at w619423
  obtain ⟨B', hB'⟩ := w816737.w057984 Q Z w336062
  have w944431 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.w775467]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w907243.2.2.2.1
  have w417284 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with w726349
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w804568 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w043364 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have w453517 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have w564360 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have w354342 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have w174783 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right w174783 (by positivity)
    have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have w598298 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ w417284 (by norm_num)
    have w626430 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ w417284
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr w944431
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have w293437 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv w293437
  have w094699 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg w094699 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have w110546 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have w469865 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have w999239 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : w904492.v999155 w.A.M (k + 1) :=
    { g := D.g, det := D.det, w560302 := D.w560302,
      z := fun u => w904492.w381057 R (Fin.lastCases (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z) ⊞₂ lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B')) (fun u' => σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) (ν u') N).Y (v908891 B' Z)) u),
      R := fun _ => R, int := fun _ => w904492.w179018 R _ }
  have w922698 : ∀ u : Fin k, D₁.z u.castSucc = w904492.w381057 R (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z) ⊞₂ lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c w702812 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w602379 w198784 σ' hσ1
    w733617 w253264 hΛ R hR1 w804568 w043364 B' Z hB' s w944985 w109850 v w573381 w275676 w401429 D₁ w105040 (fun _ => rfl) w922698 w279917 hz2
  have h2 := hB c w536415 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ w394628 w870383 J ν hν hk w198784 σ' hσ1 w733617 w253264 R
    hR1 w804568 w043364 B' Z hB' e₀ he₀ s w944985 w109850 v w573381 w275676 w401429 D D₁ w105040 w105040 w279917 w279917 hDz w530513 (fun _ => rfl) w922698 hz2
  linarith


theorem w216678 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = w904492.w004295 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)) ≤ e₀ →
      k * σ' * w249205 sc.n st + hi * w849750 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := w153456.w998421 hS (c₁ + 1)
  obtain ⟨w010438, hB⟩ := w153456.w643757 hS (c₁ + 1)
  obtain ⟨w519884, w512847⟩ := w153456.w396328 hS c₁
  refine ⟨max cH (max w010438 w519884), ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J k ν hν hk w602379 w198784 σ' hσ1 w733617 w253264 hΛ Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz w279917 w530513
  have w702812 : cH ≤ c := (le_max_left _ _).trans hc
  have w536415 : w010438 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have w230147 : w519884 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases w619423 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact w512847 c w230147 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w198784 σ' hσ1 w733617 w253264
      hΛ w619423 Z w336062 e₀ he₀ s w944985 w109850 D w105040 hDz w279917 w530513
  push_neg at w619423
  obtain ⟨B', hB'⟩ := w816737.w057984 Q Z w336062
  have w944431 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.w775467]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w907243.2.2.2.1
  have w417284 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with w726349
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w804568 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have w043364 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have w453517 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have w564360 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have w354342 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have w174783 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right w174783 (by positivity)
    have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have w598298 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ w417284 (by norm_num)
    have w626430 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ w417284
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr w944431
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have w293437 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv w293437
  have w094699 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg w094699 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have w110546 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have w469865 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have w999239 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : w904492.v999155 w.A.M (k + 1) :=
    { g := D.g, det := D.det, w560302 := D.w560302,
      z := fun u => w904492.w381057 R (Fin.lastCases (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) (fun u' => σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) (ν u') N).Y (v908891 B' Z)) u),
      R := fun _ => R, int := fun _ => w904492.w179018 R _ }
  have w922698 : ∀ u : Fin k, D₁.z u.castSucc = w904492.w381057 R (σ' • (w153456.w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c w702812 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh w716763 w605446 w328243 Θ w394628 w870383 J ν hν hk w602379 w198784 σ' hσ1
    w733617 w253264 hΛ R hR1 w804568 w043364 B' Z hB' s w944985 w109850 D₁ w105040 (fun _ => rfl) w922698 w279917 hz2
  have h2 := hB c w536415 w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ w394628 w870383 J ν hν hk w198784 σ' hσ1 w733617 w253264 R
    hR1 w804568 w043364 B' Z hB' e₀ he₀ s w944985 w109850 D D₁ w105040 w105040 w279917 w279917 hDz w530513 (fun _ => rfl) w922698 hz2
  linarith


end w920300.v307400
