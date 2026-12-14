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
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem w273390 (hM : M.v296260 = 1) (R : ℕ) (z : M.F) :
    dist z (w904492.w381057 R z) ≤ dist z (z.v311397 R) + 1 := by
  have w764905 : dist (z.v311397 R) (w904492.w381057 R z) ≤ 1 := by
    have := w560912.w756577 (θ := 0) one_pos (z.v311397 R)
    rwa [show v296260 (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.v311397 R) (w904492.w381057 R z)]

def w444893 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    w904492.v999155 M k where
  g v := w904492.w004295 (c v : OnePoint K)
  det v := w734484 (c v)
  w560302 := w318072 h
  z v := w904492.w381057 R (z v)
  R _ := R
  int v := w904492.w179018 R (z v)

variable [Infinite K] {hM : M.v296260 = 1}

theorem w027771 (hM : M.v296260 = 1) {k : ℕ} (D : w904492.v999155 M k) :
    D.v565840.v201174 ≤ (D.w492462 : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := w225675 (D.v565840.v892529 (1, 0))
  have w423081 : ∀ p : K × K, p ≠ 0 → w225675 (D.v565840.v892529 p) = N := fun p hp =>
    (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by rw [← D.v565840.w439138 hp, D.v565840.w439138 p₀])
  have hcon : ∀ v, D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (w904492.w072233 (D.det v) D.v565840 _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((w248048 _ _).trans ?_))
    rw [w423081 _ hp]
    exact mul_le_mul_of_nonneg_right ((w165265 (D.int v)).w847700 hM).1 (w603083 _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← w904492.v999155.w492462] at hsum
  have w795580 := D.w264937
  rw [w904492.v999155.w943908, D.v565840.w439138 p₀] at w795580
  nlinarith [sq_nonneg ((D.w492462 : ℝ) - 2 * N)]

theorem w346023 (L : w326873 M hM) {k : ℕ} (D : w904492.v999155 M k) : ∃ h : w560912 L.S,
    (∀ s, L.w649606 s h = D.v565840.v892529 (s, 1)) ∧ w032032 h D.w492462 ∧ L.w991640 h ≠ ∞ ∧
      (L.w991640 h).toReal ≤ (D.w492462 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, w000881, w375690, -⟩ := L.hn D
  have w423081 : ∀ s, L.w649606 s h = D.v565840.v892529 (s, 1) := fun s => w560912.ext (funext (w000881 s))
  have hle : L.w991640 h ≤ ENNReal.ofReal ((D.w492462 : ℝ) ^ 2 / 4) :=
    w375690.trans (ENNReal.ofReal_le_ofReal (w027771 hM D))
  refine ⟨h, w423081, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.w380536 0, w423081]
  exact w165265 (D.w093978 (by simp))
end w569116

theorem w365650 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1}
    (L : w326873 M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).v311397 R) ≤ τ)
    (hβ : ∀ s, dist (w512847 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : w560912 L.S, w032032 χ R ∧ L.w991640 χ ≠ ∞ ∧ (L.w991640 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.w649606 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := w444893 _ hc R fun v : Fin k => Φ (v : ℕ)
  have w181890 : (D.w492462 : ℝ) = k * R := by simp [w904492.v999155.w492462, D, w444893]
  obtain ⟨h, w423081, w086314, hfin, w375690⟩ := w346023 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [w181890, hk'.ne'] using w086314.smul (k : ℝ≥0)⁻¹
  · rw [L.w094596]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.w094596, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact w375690.trans_eq (by rw [w181890]; ring)
  · have w833458 := (w511303 p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((w273390 hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w833458
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.w587058, w423081, ← w994040 p hc hM D (fun _ => rfl) s, hΦ, w903466.v039638,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (w512847 p (fun v : Fin k => (v : ℕ)) D.z s)
      (w512847 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end w357961.w080701.w565168
