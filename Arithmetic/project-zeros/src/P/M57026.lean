module

public import P.M53687
public import P.M54296
public import P.M24607
public import P.M63235
public import P.M74900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w546903 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) → (∀ u, D₁.g u = w320320 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
        w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w181343⟩ := w052011.w964162 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ w394628 w870383 J k ν hν hk
    w602379 w198784 σ' hσ1 w733617 w253264 R hR1 w043364 w870891 B' Z w182151 e₀ he₀ s w944985 hs D D₁ w105040 w211838 hDz w248432 w522963
  obtain ⟨hU, hA1, hA2, w427030, w848249, hF, w804405, w133356, w168476, w405464, w750881, hT, hε0, w316566⟩ :=
    w181343 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ w394628 w870383 J σ' hσ1 w733617 R w043364 B' Z w182151
  have w512847 : w369767 Z := w369767.comp w182151 (v477383.w650351 (Φ := Box Q) (Γ := Box N))
  have hB : w369767 B' := w369767.comp w182151 (v477383.w668252 (Γ := Box Q) (Φ := Box N))
  obtain ⟨w335074, w909434, w324750, -⟩ := hU s w944985
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have w732630 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ≤
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := w703644.w853689 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))
      ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) (w851296 w.A.tow058570 B')
    linarith
  have w894379 : v050344 B' (σ' • w851296 w.A.tow058570 B') := (w140289 B').1.smul σ' _ (w866599 hB.1)
  have w833458 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      w225675 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := w477437.w190116 y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B')
    have e2 := w703644.w156876 (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (σ' • w851296 w.A.tow058570 B')
    rw [w889675, w889675] at e2
    have w694113 := mul_le_mul_of_nonneg_left (hU u hu).2.1 w732630
    have w033666 := mul_le_mul_of_nonneg_left hF w732630
    linarith
  have w293437 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left w168476 w293437
  have h1 : ∀ u, dist (D₁.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [w522963 u]; exact (hU (ν u) (w198784 u)).2.2.2
  have core := w616456.w000120 (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs w182151 D D₁ w105040 w211838
    (fun u => σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) (fun _ => σ' • w851296 w.A.tow058570 B')
    (fun u => (w140289 Z).1.smul σ' _ ((w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).fix Z w512847)) (fun _ => w894379) hDz h1
    ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z)
    ((w828377 e (fun α => (J α).tow223076.tow889322) s N).fix Z w512847) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).mean Z w512847) w335074
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have w484146 : w225675 (D₁.v565840.v892529 ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := w703644.w055404 D₁ hp0
    have e2 : ∑ u, w225675 (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => w833458 (ν u) (w198784 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have w694113 : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have w870350 := w616456.w358945 (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    w578897 (Nat.cast_nonneg k) (by linarith) (w603083 _) w909434 w324750 hA1 hA2 w427030 w848249 w750881 hε0.le w316566 w259957 hT he₀
    (by norm_num) (by norm_num) (w603083 _) hnx (by rw [hsum]) w484146
  linarith

theorem w399261 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = w320320 (ν u)) → D.g (Fin.last k) = w320320 v → D₁.g (Fin.last k) = w320320 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
      D₁.z (Fin.last k) = w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z) ⊞₂
        lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B')) →
        w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w181343⟩ := w052011.w964162 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ w394628 w870383 J k ν hν hk
    w198784 σ' hσ1 w733617 w253264 R hR1 w043364 w870891 B' Z w182151 e₀ he₀ s w944985 hs v w573381 w275676 w401429 D D₁ w105040 w211838 w279917 w565741 hDz w530513
    w248432 w522963 w091189
  obtain ⟨hU, hA1, hA2, w427030, w848249, hF, w804405, w133356, w168476, w405464, w750881, hT, hε0, w316566⟩ :=
    w181343 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ w394628 w870383 J σ' hσ1 w733617 R w043364 B' Z w182151
  have w512847 : w369767 Z := w369767.comp w182151 (v477383.w650351 (Φ := Box Q) (Γ := Box N))
  have hB : w369767 B' := w369767.comp w182151 (v477383.w668252 (Γ := Box Q) (Φ := Box N))
  obtain ⟨w335074, w909434, w324750, -⟩ := hU s w944985
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have w732630 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ≤
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := w703644.w853689 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))
      ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) (w851296 w.A.tow058570 B')
    linarith
  have w894379 : v050344 B' (σ' • w851296 w.A.tow058570 B') := (w140289 B').1.smul σ' _ (w866599 hB.1)
  have w833458 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      w225675 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := w477437.w190116 y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B')
    have e2 := w703644.w156876 (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (σ' • w851296 w.A.tow058570 B')
    rw [w889675, w889675] at e2
    have w694113 := mul_le_mul_of_nonneg_left (hU u hu).2.1 w732630
    have w033666 := mul_le_mul_of_nonneg_left hF w732630
    linarith
  have w293437 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left w168476 w293437
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w846707 : 0 ≤ lo := by linarith
  have w256465 : 4 * lo ≤ k * σ' := by linarith
  have hn1 : w225675 (w851296 w.A.tow058570 (w938815 e v Z)) ≤ sc.T := w804405 (fun (z : Box N) π => e.w381272 v z (e.up π))
  have hn2 : w225675 (w851296 w.A.tow058570 (w938815 e v B')) ≤ sc.T := w133356 (fun (z : Box Q) π => e.w381272 v z (e.up π))
  have w428503 : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ w846707]
    have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
    have e1 := mul_le_mul_of_nonneg_left w405464 w846707
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) w736210
    linarith
  have hlast := w052011.w662805 (w477437.w473373 w512847.1 (fun (z : Box N) π => e.w381272 v z (e.up π))) (w477437.w473373 hB.1 (fun (z : Box Q) π => e.w381272 v z (e.up π)))
    (by linarith) hε0 w316566 hn1 hn2 lo.toNNReal w428503
  obtain ⟨ν', w522114, w597604⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [w597604, w522114] at hab; exact absurd hab.symm (w275676 j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [w597604, w522114] at hab; exact absurd hab (w275676 i)
      | cast j => rw [w522114, w522114] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w597604]; exact w401429
    | cast j => rw [w522114]; exact hs j
  have w678409 : ∀ u, D.g u = w320320 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w597604]; exact w279917
    | cast j => rw [w522114]; exact w105040 j
  have w875174 : ∀ u, D₁.g u = w320320 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [w597604]; exact w565741
    | cast j => rw [w522114]; exact w211838 j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z))
      (fun u => σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨w553413, w635949, hQl⟩ : ∃ w553413 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, w553413 u.castSucc = σ' • w851296 w.A.tow058570 B') ∧
      w553413 (Fin.last k) = lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v B'))
      (fun _ => σ' • w851296 w.A.tow058570 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨w406597, w943137, w982584⟩ : ∃ w406597 : Fin (k + 1) → ℝ, (∀ u : Fin k, w406597 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      w406597 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, v050344 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact w477437.w824673 w512847.1 (fun (z : Box N) π => e.w381272 v z (e.up π)) _
    | cast j => rw [hPc j]; exact (w140289 Z).1.smul σ' _ ((w828377 e (fun α => (J α).tow223076.tow889322) (ν j) N).fix Z w512847)
  have hQ : ∀ u, v050344 B' (w553413 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact w477437.w824673 hB.1 (fun (z : Box Q) π => e.w381272 v z (e.up π)) _
    | cast j => rw [w635949 j]; exact w894379
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact w530513
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ w553413 u) ≤ w406597 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, w982584, w091189]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ w846707]
      linarith
    | cast j => rw [hPc j, w635949 j, w943137 j, w522963 j]; exact (hU (ν j) (w198784 j)).2.2.2
  have core := w616456.w000120 hν' hs' w182151 D D₁ w678409 w875174 P w553413 hP hQ h0 h1
    ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z)
    ((w828377 e (fun α => (J α).tow223076.tow889322) s N).fix Z w512847) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).mean Z w512847) w335074
  have w577600 : ∀ j : Fin k, w225675 (D₁.z j.castSucc) ≤ w406597 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, w635949 j, w943137 j] at e1
    rw [w943137 j]
    exact w833458 (ν j) (w198784 j) _ e1
  have w760926 : w225675 (D₁.z (Fin.last k)) ≤ w406597 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := w477437.w190116 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ w553413 (Fin.last k))
    have e2 := w703644.w156876 (P (Fin.last k)) (w553413 (Fin.last k))
    have w694113 : w225675 (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, w889675, Real.coe_toNNReal _ w846707]; exact mul_le_mul_of_nonneg_left hn1 w846707
    have w033666 : w225675 (w553413 (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, w889675, Real.coe_toNNReal _ w846707]; exact mul_le_mul_of_nonneg_left hn2 w846707
    linarith [h1 (Fin.last k)]
  have w903181 := w477437.w241898 w406597 (fun u => w225675 (D₁.z u)) w732630 hε0.le w404670 w846707 w256465 w943137 w982584 w577600 w760926
  have w484146 := (w703644.w055404 D₁ hp0).trans w903181.2
  have w870350 := w616456.w358945 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) w578897 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (w603083 _) w909434 w324750 hA1 hA2
    w427030 w848249 w750881 hε0.le w316566 w259957 hT he₀ (by norm_num) (by norm_num) (w603083 _) hnx w903181.1 w484146
  linarith

theorem w643757 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = w320320 (ν u)) → D.g (Fin.last k) = w904492.w004295 OnePoint.infty →
      D₁.g (Fin.last k) = w904492.w004295 OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
      D₁.z (Fin.last k) = w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂
        hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) →
        w530770 (D₁.v565840.v892529 ((s : ℚ), 1)) ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) := by
  obtain ⟨c₀, -, w181343⟩ := w052011.w964162 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ w394628 w870383 J k ν hν hk
    w198784 σ' hσ1 w733617 w253264 R hR1 w043364 w870891 B' Z w182151 e₀ he₀ s w944985 hs D D₁ w105040 w211838 w279917 w565741 hDz w530513
    w248432 w522963 w091189
  obtain ⟨hU, hA1, hA2, w427030, w848249, hF, w804405, w133356, w168476, w405464, w750881, hT, hε0, w316566⟩ :=
    w181343 c hc w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ w394628 w870383 J σ' hσ1 w733617 R w043364 B' Z w182151
  have w512847 : w369767 Z := w369767.comp w182151 (v477383.w650351 (Φ := Box Q) (Γ := Box N))
  have hB : w369767 B' := w369767.comp w182151 (v477383.w668252 (Γ := Box Q) (Φ := Box N))
  obtain ⟨w335074, w909434, w324750, -⟩ := hU s w944985
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have w732630 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ≤
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := w703644.w853689 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))
      ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) (w851296 w.A.tow058570 B')
    linarith
  have w894379 : v050344 B' (σ' • w851296 w.A.tow058570 B') := (w140289 B').1.smul σ' _ (w866599 hB.1)
  have w833458 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      w225675 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := w477437.w190116 y (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ σ' • w851296 w.A.tow058570 B')
    have e2 := w703644.w156876 (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (σ' • w851296 w.A.tow058570 B')
    rw [w889675, w889675] at e2
    have w694113 := mul_le_mul_of_nonneg_left (hU u hu).2.1 w732630
    have w033666 := mul_le_mul_of_nonneg_left hF w732630
    linarith
  have w293437 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left w168476 w293437
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w846707 : 0 ≤ hi := by linarith
  have w256465 : 4 * hi ≤ k * σ' := by linarith
  have hn1 : w225675 (w851296 w.A.tow058570 (w201639 e Z)) ≤ sc.T := w804405 (fun (z : Box N) (x : Pl ⊕ w776805) => z (w716979 e x))
  have hn2 : w225675 (w851296 w.A.tow058570 (w201639 e B')) ≤ sc.T := w133356 (fun (z : Box Q) (x : Pl ⊕ w776805) => z (w716979 e x))
  have w428503 : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ w846707]
    have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
    have e1 := mul_le_mul_of_nonneg_left w405464 w846707
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) w736210
    linarith
  have hlast := w052011.w662805 (w477437.w473373 w512847.1 (fun (z : Box N) (x : Pl ⊕ w776805) => z (w716979 e x))) (w477437.w473373 hB.1 (fun (z : Box Q) (x : Pl ⊕ w776805) => z (w716979 e x)))
    (by linarith) hε0 w316566 hn1 hn2 hi.toNNReal w428503
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z))
      (fun u => σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨w553413, w635949, hQl⟩ : ∃ w553413 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, w553413 u.castSucc = σ' • w851296 w.A.tow058570 B') ∧
      w553413 (Fin.last k) = hi.toNNReal • w851296 w.A.tow058570 (w201639 e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e B'))
      (fun _ => σ' • w851296 w.A.tow058570 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨w406597, w943137, w982584⟩ : ∃ w406597 : Fin (k + 1) → ℝ, (∀ u : Fin k, w406597 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      w406597 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, v050344 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact w477437.w824673 w512847.1 (fun (z : Box N) (x : Pl ⊕ w776805) => z (w716979 e x)) _
    | cast j => rw [hPc j]; exact (w140289 Z).1.smul σ' _ ((w828377 e (fun α => (J α).tow223076.tow889322) (ν j) N).fix Z w512847)
  have hQ : ∀ u, v050344 B' (w553413 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact w477437.w824673 hB.1 (fun (z : Box Q) (x : Pl ⊕ w776805) => z (w716979 e x)) _
    | cast j => rw [w635949 j]; exact w894379
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact w530513
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ w553413 u) ≤ w406597 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, w982584, w091189]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ w846707]
      linarith
    | cast j => rw [hPc j, w635949 j, w943137 j, w522963 j]; exact (hU (ν j) (w198784 j)).2.2.2
  have core := w360827.w757492 hν hs w182151 D D₁ w105040 w211838 w279917 w565741 P w553413 hP hQ h0 h1
    ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z)
    ((w828377 e (fun α => (J α).tow223076.tow889322) s N).fix Z w512847) ((w828377 e (fun α => (J α).tow223076.tow889322) s N).mean Z w512847) w335074
  have w577600 : ∀ j : Fin k, w225675 (D₁.z j.castSucc) ≤ w406597 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, w635949 j, w943137 j] at e1
    rw [w943137 j]
    exact w833458 (ν j) (w198784 j) _ e1
  have w760926 : w225675 (D₁.z (Fin.last k)) ≤ w406597 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := w477437.w190116 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ w553413 (Fin.last k))
    have e2 := w703644.w156876 (P (Fin.last k)) (w553413 (Fin.last k))
    have w694113 : w225675 (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, w889675, Real.coe_toNNReal _ w846707]; exact mul_le_mul_of_nonneg_left hn1 w846707
    have w033666 : w225675 (w553413 (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, w889675, Real.coe_toNNReal _ w846707]; exact mul_le_mul_of_nonneg_left hn2 w846707
    linarith [h1 (Fin.last k)]
  have w903181 := w477437.w241898 w406597 (fun u => w225675 (D₁.z u)) w732630 hε0.le w404670 w846707 w256465 w943137 w982584 w577600 w760926
  have w484146 := (w703644.w055404 D₁ hp0).trans w903181.2
  have w870350 := w616456.w358945 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) w578897 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (w603083 _) w909434 w324750 hA1 hA2
    w427030 w848249 w750881 hε0.le w316566 w259957 hT he₀ (by norm_num) (by norm_num) (w603083 _) hnx w903181.1 w484146
  linarith

end w920300.v307400.w153456
