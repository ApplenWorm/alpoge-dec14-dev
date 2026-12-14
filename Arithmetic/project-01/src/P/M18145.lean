import Mathlib
set_option autoImplicit false

namespace w249175.P.w839332
open NumberField IsDedekindDomain

theorem w869194 (K : Type) [Field K] [NumberField K] (N : ℕ) (h : 0 < N) : ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (N : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ Module.finrank ℚ K * Real.log N := by
  have f := Ideal.finite_factors (I := Ideal.span {(N : 𝓞 K)}) (by simpa using h.ne')
  refine ⟨f.toFinset, fun w hw m => hw (f.mem_toFinset.2 (Ideal.dvd_span_singleton.2 m)), ?_⟩
  have d : ∏ w ∈ f.toFinset, w.asIdeal ∣ Ideal.span {(N : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun a _ b _ n => HeightOneSpectrum.isCoprime_of_ne a b n) fun w hw => f.mem_toFinset.1 hw
  have d1 := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at d1
  have p : ∀ w : HeightOneSpectrum (𝓞 K), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  rw [← Real.log_prod fun w _ => (p w).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos fun w _ => p w) (by exact_mod_cast Nat.le_of_dvd (pow_pos h _) d1)

theorem w031609 {F : Type} [Field F] {p : ℕ} [Fact p.Prime] (e : F →+* PadicAlgCl p) : ∃ v : AbsoluteValue F ℝ, IsNonarchimedean v ∧ (∀ z, v z = ‖e z‖) ∧
    ∀ n : ℕ, (p ∣ n → ‖e n‖ < 1) ∧ (¬ p ∣ n → v n = 1) := by
  have h : ∀ n : ℕ, ‖e n‖ = ‖(n : ℚ_[p])‖ := fun n => by rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  refine ⟨(NormedField.toAbsoluteValue (PadicAlgCl p)).comp e.injective, fun a b => ?_, fun _ => rfl, fun n => ⟨fun d => ?_, fun d => ?_⟩⟩
  · show ‖e (a + b)‖ ≤ max ‖e a‖ ‖e b‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  · rw [h]; exact Padic.norm_natCast_lt_one_iff.2 d
  · exact (h n).trans (le_antisymm (IsUltrametricDist.norm_natCast_le_one _ n) (not_lt.1 fun l => d (Padic.norm_natCast_lt_one_iff.1 l)))

theorem v952775 (d u Y a f : ℕ) (hd : 1 ≤ d) (hf : f ≤ u * d) (hu : u ≤ Y) (hY : 17 ≤ Y) (ha : (Y ^ Y ^ Y ^ Y ^ Y).factorial ≤ a) (H t L σ : ℝ) (h0 : 0 ≤ H) (t0 : 0 ≤ t)
    (h1 : L ≤ f ^ 3 * Y * (H + 17 * t + 1)) (h2 : σ ≤ d * L) : σ ≤ ((0 + 2 * d) ^ a : ℕ) * (H + t + 1) := by
  have a1 : Y * 5 ≤ a := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (show 2 ≤ Y ^ Y ^ Y ^ Y from le_trans (by omega) (Nat.le_self_pow (by positivity) Y))).trans
      ((Nat.self_le_factorial _).trans ha))
    rw [sq]
    exact Nat.mul_le_mul_left _ (by omega)
  have a2 : Y ^ 5 ≤ 2 ^ a := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos a1)
  have a3 : d ^ 4 ≤ d ^ a := Nat.pow_le_pow_right hd (by omega)
  have w560602 : d * (f ^ 3 * Y * 17) ≤ (0 + 2 * d) ^ a := by
    rw [zero_add, mul_pow]
    calc d * (f ^ 3 * Y * 17) ≤ d * ((Y * d) ^ 3 * Y * Y) := by gcongr; exact hf.trans (Nat.mul_le_mul_right _ hu)
      _ = Y ^ 5 * d ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul a2 a3
  have w531508 : (d : ℝ) * (f ^ 3 * Y * 17) ≤ ((0 + 2 * d) ^ a : ℕ) := by exact_mod_cast w560602
  calc σ ≤ d * (f ^ 3 * Y * (17 * (H + t + 1))) := h2.trans (mul_le_mul_of_nonneg_left (h1.trans (by gcongr; linarith)) (by positivity))
    _ = d * (f ^ 3 * Y * 17) * (H + t + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right w531508 (by positivity)

theorem w075445 (g : ℕ) : ack 5 (ack 5 g) ≤ ack 8 g := (ack_ack_lt_ack_max_add_two 5 5 g).le.trans (ack_mono_left g (by decide))

end w249175.P.w839332
