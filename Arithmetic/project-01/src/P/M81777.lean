import Mathlib
set_option autoImplicit false

namespace w341306.w816114
open Polynomial
variable {k K E σ : Type} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

theorem w942729 (c : k) (t : (MvPolynomial σ k)[X]) : c • t = C (MvPolynomial.C c) * t := Algebra.smul_def c t
theorem w430255 (c : k) (t : (MvPolynomial σ k)[X]) : (c • t).map (MvPolynomial.map (algebraMap k K)) = algebraMap k K c • t.map (MvPolynomial.map (algebraMap k K)) := by
  rw [w942729, w942729, Polynomial.map_mul, map_C, MvPolynomial.map_C]

theorem v989340 {B : Type} (b : Module.Basis B k K) (S : (MvPolynomial σ K)[X]) : ∃ T : B →₀ (MvPolynomial σ k)[X], S = T.sum fun a t => b a • t.map (MvPolynomial.map (algebraMap k K)) := by
  have ad : ∀ S S' : (MvPolynomial σ K)[X], (∃ T : B →₀ (MvPolynomial σ k)[X], S = T.sum fun a t => b a • t.map (MvPolynomial.map (algebraMap k K))) →
      (∃ T : B →₀ (MvPolynomial σ k)[X], S' = T.sum fun a t => b a • t.map (MvPolynomial.map (algebraMap k K))) →
      ∃ T : B →₀ (MvPolynomial σ k)[X], S + S' = T.sum fun a t => b a • t.map (MvPolynomial.map (algebraMap k K)) := by
    rintro _ _ ⟨T, rfl⟩ ⟨T', rfl⟩
    exact ⟨T + T', (Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Polynomial.map_add, smul_add]).symm⟩
  induction S using Polynomial.induction_on' with
  | add p q hp hq => exact ad _ _ hp hq
  | monomial n q =>
    induction q using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact ad _ _ hp hq
    | monomial α γ =>
      refine ⟨(b.repr γ).mapRange (· • monomial n (MvPolynomial.monomial α 1)) (zero_smul _ _), ?_⟩
      rw [Finsupp.sum_mapRange_index fun _ => by simp]
      simp only [w430255, smul_smul, map_monomial, MvPolynomial.map_monomial, map_one]
      rw [Finsupp.sum, ← Finset.sum_smul, smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      congr 2
      conv_lhs => rw [← b.linearCombination_repr γ, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, mul_comm]

theorem v301926 {r : ℕ} {J : Type} [Finite J] {P : (MvPolynomial σ k)[X]} (w097175 : (P.map (MvPolynomial.map (algebraMap k K))).Monic) (ξ : σ → E) (t : E)
    (ker : ∀ U : (MvPolynomial σ k)[X], U.eval₂ (MvPolynomial.aeval ξ : MvPolynomial σ k →ₐ[k] E).toRingHom t = 0 → P ∣ U) {S : Fin r → (MvPolynomial σ K)[X]} (ind : LinearIndependent K S)
    (deg : ∀ i, (S i).natDegree < (P.map (MvPolynomial.map (algebraMap k K))).natDegree) (T : J → (MvPolynomial σ k)[X])
    (sp : ∀ i, S i ∈ Submodule.span K (Set.range fun a => (T a).map (MvPolynomial.map (algebraMap k K)))) :
    ∃ f : Fin r → J, LinearIndependent k fun i => (T (f i)).eval₂ (MvPolynomial.aeval ξ : MvPolynomial σ k →ₐ[k] E).toRingHom t := by
  let π := (modByMonicHom (P.map (MvPolynomial.map (algebraMap k K)))).restrictScalars K
  obtain ⟨κ, a, ia, e, li⟩ := exists_linearIndependent' K fun a => π ((T a).map (MvPolynomial.map (algebraMap k K)))
  have := Finite.of_injective a ia
  have := Fintype.ofFinite κ
  have le : Fintype.card (Fin r) ≤ Fintype.card κ := by
    rw [← finrank_span_eq_card ind, ← finrank_span_eq_card li]
    have := FiniteDimensional.span_of_finite K (Set.finite_range ((fun a => π ((T a).map (MvPolynomial.map (algebraMap k K)))) ∘ a))
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have q : π (S i) = S i := (modByMonic_eq_self_iff w097175).2 (degree_lt_degree (deg i))
    have m := Submodule.mem_map_of_mem (f := π) (sp i)
    rw [Submodule.map_span, ← Set.range_comp, q] at m
    rw [e]
    exact m
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨a ∘ g, Fintype.linearIndependent_iff.2 fun c z i => (map_eq_zero (algebraMap k K)).1 (Fintype.linearIndependent_iff.1 (li.comp g g.injective) (fun i => algebraMap k K (c i)) ?_ i)⟩
  have d := map_dvd (MvPolynomial.map (algebraMap k K)) (ker (∑ i, c i • T (a (g i))) (by
    rw [eval₂_finsetSum, ← z]
    exact Finset.sum_congr rfl fun i _ => by rw [w942729, eval₂_mul, eval₂_C, Algebra.smul_def]; simp))
  have q : π _ = 0 := (modByMonic_eq_zero_iff_dvd w097175).2 d
  rw [Polynomial.map_sum, map_sum] at q
  exact (Finset.sum_congr rfl fun i _ => by rw [w430255, map_smul]; rfl).trans q

theorem w857491 {ι : Type} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) (j : ℕ) : (∑ i, a i) ^ j ≤ Fintype.card ι ^ j * ∑ i, a i ^ j := by
  obtain ⟨l, hl⟩ := Finite.exists_max a
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => h i) (Finset.sum_le_card_nsmul _ _ _ fun i _ => hl i) j).trans ?_
  rw [nsmul_eq_mul, mul_pow, Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => a i ^ j) (fun i _ => pow_nonneg (h i) j) (Finset.mem_univ l)) (by positivity)

theorem w236842 {M p m j : ℕ} {s D : ℂ} {x : Fin M → ℂ} {y : Fin p → ℂ} {B : ℝ} (w109557 : D ≠ 0) (h : ‖s‖ ^ 2 * (∑ b, ‖x b / D ^ 1‖ ^ 2) ^ m ≤ B * (1 + ∑ i, ‖y i‖ ^ 2) ^ j) (b : Fin M) :
    ‖s * x b ^ m‖ ^ 2 ≤ |B| * (p + 1 : ℕ) ^ j * ∑ l, ‖D ^ m * (Fin.cons 1 y : Fin (p + 1) → ℂ) l ^ j‖ ^ 2 := by
  have e1 : ‖s * x b ^ m‖ ^ 2 = ‖s‖ ^ 2 * (‖x b / D ^ 1‖ ^ 2) ^ m * (‖D‖ ^ m) ^ 2 := by
    have := norm_ne_zero_iff.2 w109557
    rw [norm_mul, norm_pow, pow_one, norm_div, pow_right_comm, div_pow]
    field_simp
  have e2 : ∑ l, ‖D ^ m * (Fin.cons 1 y : Fin (p + 1) → ℂ) l ^ j‖ ^ 2 = (∑ l, (‖(Fin.cons 1 y : Fin (p + 1) → ℂ) l‖ ^ 2) ^ j) * (‖D‖ ^ m) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_pow, norm_pow]; ring
  have w694113 : 1 + ∑ i, ‖y i‖ ^ 2 = ∑ l, ‖(Fin.cons 1 y : Fin (p + 1) → ℂ) l‖ ^ 2 := by simp [Fin.sum_univ_succ]
  rw [e1, e2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Finset.single_le_sum (f := fun b => ‖x b / D ^ 1‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)) m) (by positivity)).trans (h.trans ?_)) (by positivity)
  rw [w694113, mul_assoc]
  exact mul_le_mul (le_abs_self B) ((w857491 (fun _ => by positivity) j).trans_eq (by rw [Fintype.card_fin])) (by positivity) (abs_nonneg B)

theorem w376445 {R : Type} [CommRing R] [Algebra k R] {p : ℕ} (y : Fin p → R) (l : Fin (p + 1)) :
    MvPolynomial.aeval y ((Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l) = (Fin.cons 1 y : Fin (p + 1) → R) l := by
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

end w341306.w816114
