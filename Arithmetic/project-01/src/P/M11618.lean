import P.M02876

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module w341306 w341306.w618655 w675311.E
namespace w675311.W
theorem w460001.w630540 {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (v.valuation K).valuationSubring :=
  inferInstance
theorem w460001.w694196 (up : w177987) : ∃ U : ℕ → ℕ, Computable U ∧ ∀ (a b : ℕ) (c κ : ℕ → ℕ → ℕ → ℕ), w063834.v804745 a b c →
    (∀ N d r, 1 ≤ r → ∃ σ, N + d ≤ σ ∧ U σ ≤ κ N d r ∧ c N (U σ) r ≤ κ N d r) → w403748.v804745 a b κ := by
  obtain ⟨U, hU, h⟩ := up
  refine ⟨U, hU, fun a b c κ w k N n d K _ _ S => ?_⟩
  obtain ⟨σ, w456038, w475049, w303567⟩ := k N d (finrank ℚ K) finrank_pos
  have c0 : 0 ≤ w341306.w063834.v966035 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _))
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.2 w303567) c0
  obtain ⟨T, t1, t2, w823203⟩ := w N n (U σ) K S
  exact ⟨T, t1.trans (Real.exp_le_exp.2 l), fun J m => (t2 J m).imp fun G g => ⟨g.1, fun f x => ⟨(g.2 f x).1.totalDegree_le.trans w475049, fun α => ((g.2 f x).2 α).trans l⟩⟩,
    fun I m ln g => w823203 I (h σ N n d a b K I w456038 m).1 ln fun v x => (h σ N n d a b K I w456038 m).2 _ (w460001.w630540 v) (g v x)⟩
theorem w570303 : v119115 → w087046 → w552825 → w177987 → w798481 := by
  intro _ k cm up
  obtain ⟨U, hU, h⟩ := w460001.w694196 up
  have c : ∀ g, Computable g → Computable fun σ => g (σ + U σ) + U σ := fun g x => ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1
  constructor <;> rintro ⟨G, hG, w⟩ <;> obtain ⟨g, x, m, l⟩ := cm G hG
  · exact ⟨_, c g x, fun a a0 => h a 0 _ _ (w a a0) fun N d r r1 => ⟨N + d + a, le_self_add, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
      Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩⟩
  · exact ⟨_, c g x, fun a b a0 w277002 => h a b _ _ (w a b a0 w277002) fun N d r _ => ⟨N + d + a + b + r, by omega, le_add_self, ((l _).trans (m (by omega))).trans le_self_add⟩⟩
end w675311.W
