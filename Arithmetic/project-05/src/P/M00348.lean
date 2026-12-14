module

public import P.M37473
public import P.M38292

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

section w569116
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w165265 {z : M.F} {R : ℕ} (h : w904492.w327685 z R) : w032032 z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem w273390 (hM : M.v296260 = 1) (R : ℕ) (z : M.F) : dist z (w904492.w381057 R z) ≤ dist z (z.v311397 R) + 1 := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.v311397 R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, w904492.w381057] using w560912.w756577 (θ := 0) one_pos (z.v311397 R)

def w444893 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : w904492.v999155 M k where
  g v := w904492.w004295 (c v : OnePoint K)
  det v := w734484 (c v)
  w560302 := w318072 h
  z v := w904492.w381057 R (z v)
  R _ := R
  int v := w904492.w179018 R (z v)

variable [Infinite K] {hM : M.v296260 = 1}

theorem w027771 (hM : M.v296260 = 1) {k : ℕ} (D : w904492.v999155 M k) : D.v565840.v201174 ≤ (D.w492462 : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := w225675 (D.v565840.v892529 (0, 1))
  have fib : ∀ p ≠ 0, w225675 (D.v565840.v892529 p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (w603083 _) (w603083 _), ← D.v565840.w439138 hp, ← D.v565840.w439138 pt]
  have con : ∀ v, D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (w904492.w072233 (D.det v) D.v565840 _ _ (D.int v)).2.trans ((le_abs_self _).trans ((w248048 _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((w165265 (D.int v)).w847700 hM).1 (w603083 _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.w264937
  rw [w904492.v999155.w943908, D.v565840.w439138 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← w904492.v999155.w492462] at sum
  nlinarith [sq_nonneg (D.w492462 - 2 * N)]

theorem w346023 (L : w326873 M hM) {k : ℕ} (D : w904492.v999155 M k) : ∃ h : w560912 L.S,
    (∀ s, L.w649606 s h = D.v565840.v892529 (s, 1)) ∧ w032032 h D.w492462 ∧ L.w991640 h ≠ ∞ ∧ (L.w991640 h).toReal ≤ (D.w492462 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.w649606 s h = D.v565840.v892529 (s, 1) := fun s => w560912.ext (funext (ev s))
  refine ⟨h, fib, (L.w380536 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact w165265 (D.w093978 (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (w027771 hM D)))
end w569116

theorem w365650 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).v311397 R) ≤ τ)
    (hβ : ∀ s, dist (w512847 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : w560912 L.S, w032032 χ R ∧ L.w991640 χ ≠ ∞ ∧ (L.w991640 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.w649606 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := w444893 _ hc R fun v : Fin k => Φ (v : ℕ)
  have w492462 : (D.w492462 : ℝ) = k * R := by simp [w904492.v999155.w492462, D, w444893]
  obtain ⟨h, fib, range, fin, dg⟩ := w346023 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [w492462, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.w094596]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.w094596, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [w492462]; ring)
  · have w994276 : dist (w512847 p (fun v : Fin k => (v : ℕ)) D.z s) (w512847 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (w511303 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (w273390 hM R _).trans (add_le_add_left (clip _) 1)
    have w913620 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.w587058, fib, ← w994040 p hc hM D (fun _ => rfl) s, w913620, w903466.v039638, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (w512847 p (fun v : Fin k => (v : ℕ)) D.z s)
      (w512847 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end w357961.w080701.w565168
