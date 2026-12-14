module

public import P.M22798
public import P.M40405

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w843326
open w883580

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w079781 (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem w165846 {ε : ℝ≥0} (x : ℝ≥0) : w079781 ε x ≤ x := by
  unfold w079781
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem w784519 {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - w079781 ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < w079781 ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = w079781 ε x + ε := by unfold w079781; ring
  have : (x : ℝ) < (w079781 ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem w949141 (ε : ℝ≥0) : Monotone (w079781 ε) := fun x y h => by
  unfold w079781
  gcongr

theorem w896170 (ε : ℝ≥0) : w079781 ε 0 = 0 := by simp [w079781]

theorem w562795 {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => w079781 ε (f μ) := by
  unfold w079781
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def w646621 (ε : ℝ≥0) (a : w354910 L) : w354910 L := fun τ k μ => w079781 ε (a τ k μ)

theorem w786112 {g : w566519} {m : ℕ} {a : w354910 L} (ε : ℝ≥0) (ha : w354910.w662836 g m a) : w354910.w662836 g m (w646621 ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => w562795 (hm k) ε, ⟨B, fun k μ => (w165846 _).trans (hB k μ)⟩,
    fun k μ => w949141 ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (w165846 _).trans (h1 k μ)⟩
  · funext μ
    simp [w646621, hz k hk, w896170]
  · simp only [w646621]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [w646621]
    rw [h0 k μ hμ, w896170]

theorem w895288 {g : w566519} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.w158275 i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.w890138
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.w751549.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def v749107 (g : w566519) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem w296547 (g : w566519) (i : ℕ) : v749107 g i ∈ g.w158275 i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.w751549, le_rfl⟩
  nlinarith [g.w890138]

def v775217 (g : w566519) (n N : ℕ) (ε : ℝ≥0) (a : w354910 L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (v749107 g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem w507554 {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem w672277 {g : w566519} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : w354910 L}
    (ha : w354910.w662836 g m a) (hb : w354910.w662836 g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : v775217 g n N ε a = v775217 g n N ε b) : w646621 ε a = w646621 ε b := by
  funext τ k μ
  simp only [w646621]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      have hp := w296547 g i
      rw [(ha τ).2.1.1 k i hi μ w494011 _ hp, (hb τ).2.1.1 k i hi μ w494011 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [v775217] at hc
      rw [min_eq_right (w507554 hN ((ha τ).2.2 k _)),
        min_eq_right (w507554 hN ((hb τ).2.2 k _))] at hc
      simp only [w079781, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem w657366 {g : w566519} {m : ℕ} {a : w354910 L} (ha : w354910.w662836 g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    w060503 m a (w646621 ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (w646621 ε a τ k μ : ℝ) * w646621 ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * w646621 ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (w895288 hi hmem))
    have w463900 : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.w751549.ne', Real.log_exp]
    rw [← w463900]
    refine w696484.w562882 ((ha τ).1.1 k) (w562795 ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (w165846 _).trans ((ha τ).2.2 k μ)) g.w751549 ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (by have := g.w890138; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [w646621, h0, w896170]
    · intro μ
      have h1 : ((w079781 ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast w165846 _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (w079781 ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact w784519 hε _
  unfold w060503 w979548 w081091
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ w354584 : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end w920300.v476373.w843326
