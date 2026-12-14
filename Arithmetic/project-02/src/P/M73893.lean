import P.M86992
import P.M89383

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w777081
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem w631086 {e : ℕ} (he : 0 < e) {u : ℂ → ℝ} {a c : ℝ}
    (hu : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |u s - a * Real.log (‖s‖ ^ 2)| ≤ c) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), |∑ s ∈ Polynomial.nthRootsFinset e t, u s - a * Real.log (‖t‖ ^ 2)| ≤ e * c := by
  obtain ⟨ρ, hA, hρ⟩ := ((v728938.w197668 he hu).and self_mem_nhdsWithin).exists
  filter_upwards [v728938.w090159 one_pos hρ] with t ht
  have hcard := v728938.v601270 he ht.1
  have w681963 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have hsum : a * Real.log (‖t‖ ^ 2) = ∑ s ∈ Polynomial.nthRootsFinset e t, a * Real.log (‖s‖ ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => a * Real.log (‖t‖ ^ 2) / e) fun s hs => by
      rw [← (Polynomial.mem_nthRootsFinset he t).1 hs, norm_pow, pow_right_comm, Real.log_pow _ e]
      field_simp]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ w681963]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun s hs => hA ?_).trans_eq ?_)
  · have hs' := (Polynomial.mem_nthRootsFinset he t).1 hs
    refine ⟨fun h0 => ht.1 (by rw [← hs', h0, zero_pow he.ne']), ?_⟩
    rw [← norm_pow, hs']
    simpa using ht.2
  · rw [hcard, nsmul_eq_mul]

theorem w100305 (h : C.w038698 β e σ r) {φ : X → ℝ} {a : Fin k → ℝ}
    (ha : ∀ i, w253765 (σ i) φ (a i)) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |∑ᶠ x ∈ C.v288850 (fun _ => w946858 b 1 t), φ x - (∑ i with β i = b, a i) * Real.log (‖t‖ ^ 2)| ≤ c := by
  choose c hc using ha
  refine ⟨∑ i with β i = b, e i * c i, ?_⟩
  filter_upwards [v728938.w090159 one_pos h.1,
    eventually_all.2 fun i => w631086 (h.2.2.1 i).1 (hc i)] with t ht hi
  rw [v728938.w199649 h hb ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

theorem w511073 (sh : w742713) (hC : C.w169128) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {φ : X → ℝ} (hφ : ContinuousOn φ C.Ω) :
    ∃ c, ∀ z ∈ K, |∑ᶠ x ∈ C.v288850 (fun _ => z), φ x| ≤ c :=
  hK.exists_bound_of_continuousOn ((w606155 sh hC hφ).comp
    (f := fun (z : ℂ) (_ : Fin 1) => z) (by fun_prop) hΔ)

end w439130.w705092.v776857.w777081
