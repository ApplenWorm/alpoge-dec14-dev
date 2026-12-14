module

public import P.M80313

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace w372599

def w701048 (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ) (τ : w624524 (2 * m * h) k)
    (μ : w379801 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : v412880 (w566519 m)) (σ : ℝ), v026118 F.d →
    (∀ α, F.val (w156992 (L 0) (target α)) ≤ σ) →
    F.val (w156992 (v108763 L τ) fun e => w545243 (w387122 e)) + h * k * q * Real.log (Fintype.card Q) * w461774 F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev w494574 (g k : ℕ) := {p : w624524 g k × (w379801 g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def v638967 {g k : ℕ} (p : w494574 g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem w114446 (g : ℕ) : Fintype.card (w379801 g) = g ^ 2 := by simp

theorem w746486 {g k : ℕ} (p : w494574 g k) : v638967 p ≤ k * g ^ 2 := by
  have : v638967 p ≤ ∑ _s : w379801 g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, w114446, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def w188396 (q : ℕ) (B : (v879065 (2 * m * h) → Fin k → Q) → ℚ) :
    (w566519 m → (v879065 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  w595371 (push (fun e => w545243 (w387122 e)) B) (v930599 m (Fin (h * k * q) → Q))

noncomputable def w423026 (ε : ℝ) (q : ℕ) (p : w494574 (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - v638967 p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem w330829 (hε : 0 ≤ ε) (p : w494574 (2 * m * h) k) : 0 ≤ w423026 ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - v638967 p := sub_nonneg.2 (by exact_mod_cast w746486 p)
  unfold w423026
  positivity

theorem w111712 [Nonempty Q] (F : v412880 (w566519 m)) (B : (v879065 (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (w156992 (w188396 q B) id) ≤
      F.val (w156992 B fun e => w545243 (w387122 e)) + h * k * q * Real.log (Fintype.card Q) * w461774 F.d := by
  refine (F.v904578 _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [w746545]
  simp [mul_comm]

theorem w982532 {g : ℕ} (μ : w379801 g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : w379801 g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, w114446, nsmul_eq_mul, Nat.cast_pow] at this

theorem w317551 [Nonempty Q] (hb : w701048 ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (w651222 → Q) → ℚ) (p : w494574 (2 * m * h) k)
    (F : v412880 (w566519 m)) (σ : ℝ) (hF : v026118 F.d) (hσ : ∀ α, F.val (w156992 (L 0) (target α)) ≤ σ) :
    F.val (w156992 (w188396 q (v108763 L p.1.1)) id) ≤
      v638967 p / (2 * m * h : ℕ) * σ + w423026 ε q p * Real.log (Fintype.card Q) := by
  refine (w111712 F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have w776071 := w982532 (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← v638967, w423026]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (v638967 p * σ + (k * g ^ 2 - v638967 p) * (4 * u) + 4 * names) / g =
      v638967 p / g * σ + (k * g ^ 2 - v638967 p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem w342403 [Nonempty Q] (hb : w701048 ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (w651222 → Q) → ℚ) {D : (w651222 → Q) → ℚ}
    (hD : ∀ (F : v412880 (w566519 m)) y, F.val (w156992 (L 0) y) ≤ F.val (w156992 D y)) (p : w494574 (2 * m * h) k)
    (F : v412880 (w566519 m)) :
    F.val (w156992 (w188396 q (v108763 L p.1.1)) id) ≤ v638967 p / (2 * m * h : ℕ) * F.val (w156992 (v205952 m D) id) +
      w423026 ε q p * F.val (w156992 (v386819 (w168261 m) w539099 (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.w130503 (w922022 hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := w330829 (q := q) hε p
  have w844735 := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (w156992 (w188396 q (v108763 L p.1.1)) id) ≤
      v638967 p / (2 * m * h : ℕ) * F.val (w156992 (v205952 m D) id) + w423026 ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := w857166 F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (w922022 hm e he).le)
    have := w317551 hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (w465676 _ D α)
    rw [v412880.w068595, v412880.w068595, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => v638967 p / (2 * m * h : ℕ) * F.val (w156992 (v205952 m D) id) +
      w423026 ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (v638967 p / (2 * m * h : ℕ) *
        F.val (w156992 (v205952 m D) id) + w423026 ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end w372599

end w357961
