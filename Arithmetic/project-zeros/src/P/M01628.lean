module
public import P.M93821
public import P.M20510
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

namespace w738769

theorem w650086 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : w849085 m a) (hmn : m ≤ n) : w849085 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end w738769

theorem w319533 (hS : w416668) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : w816080) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.w514595 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ w111917 c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      w152899 e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := w920300.v476208.w855291.w635191 hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ w813904 hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, w414016, -, hee, w633919, hτ, w106278, -, -, w365556⟩ := hci w sc g (w111917.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have w541066 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have w307765 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast w307765 α
  have w146387 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast w307765 α
  have w227398 : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (w332728 α)]
    exact Real.exp_le_exp.mpr (w181343.w328857 α)
  have w236722 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := w181343.w118401 α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have w384177 : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (w146387 α) (Nat.cast_nonneg _)
  have w578035 : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have w441559 : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.w487912
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (w227398 α) (w332728 α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have w713276 : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos w541066 (w307765 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.w514595 sc' (K * Q α) (st α)) := fun α =>
    w365556 (st α) (K * Q α) (w738769.w650086 (w181343.w321324 α) w181343.depth) (w181343.tiles α) (w181343.le_one α)
      (w384177 α) (w578035 α)
  refine ⟨sc', fun α => K * Q α, w713276, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, w633919, hτ, w106278,
    ?_, ?_, ?_⟩
  · rw [w414016]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (w236722 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (w332728 α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos w541066 (w307765 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (w578035 α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := w181343.w833329 π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end w920300.v307400
